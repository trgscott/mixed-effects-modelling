# ==============================================================================
# Non-finite Complementation After 'help':
# Evidence from British and American English Across Time and Syntax
# ==============================================================================
#
# Reproducible analysis script accompanying the research paper:
#   "Non-finite complementation after help: Evidence from British and American
#    English across time and syntax" (LELA60112)
#
# Dataset:
#   142,490 tokens of verb 'help' + non-finite complement (1708-2014) compiled
#   from nine corpora spanning British English (BrE: BNC 1994 spoken/written,
#   Spoken BNC 2014, Old Bailey, Hansard, CLMET-3) and American English
#   (AmE: COHA, COCA, Brown).
#
# Outputs reproduced:
#   - Dataset summary statistics and earliest/latest corpus examples (Sec. 3-4)
#   - Table 1: Nested mixed-effects logistic regression & diagnostics (Sec. 4.1)
#   - Figure 1: Diachronic bare-infinitive trajectories by Variety (Sec. 4.1)
#   - Figure 2: Variety x Horror aequi strip plot & mixed-effects model (Sec. 4.2)
#   - Figure 3: To-infinitive probability by Inflection, Variety & Mode (Sec. 4.3)
#   - Optional: Profile/bootstrapped CIs and full nested LRT comparisons
#
# Usage:
#   Run from the repository root or from the R/ directory:
#     Rscript R/help_complementation_analysis.R
# ==============================================================================

# ------------------------------------------------------------------------------
# 1. Configuration & Packages
# ------------------------------------------------------------------------------

SAVE_PLOTS            <- TRUE       # Save 300 DPI PNG figures to FIGURES_DIR
FIGURES_DIR           <- "figures"  # Output folder when SAVE_PLOTS = TRUE
RUN_SLOW_CIS          <- FALSE      # Profile confint() & bootstrapped ICC CI (~5-15 min)
RUN_MODEL_COMPARISONS <- FALSE      # Nested Corpus/Text LRTs for Horror & Inflection (~5-10 min)

DATA_CANDIDATES <- c(
  file.path("R", "FullData.txt"),
  "FullData.txt"
)

# Consistent visual palette across all figures
COL_AME       <- "cornflowerblue"
COL_AME_DARK  <- "blue"
COL_AME_WRIT  <- "darkblue"
COL_BRE       <- "deeppink3"
COL_BRE_DARK  <- "red"
COL_BRE_WRIT  <- "darkred"

options(scipen = 999)

required_pkgs <- c("reshape2", "scales", "lme4", "car", "Hmisc", "performance")
missing_pkgs  <- required_pkgs[!vapply(required_pkgs, requireNamespace, logical(1), quietly = TRUE)]
if (length(missing_pkgs) > 0L) {
  stop(
    "Missing required R package(s): ", paste(missing_pkgs, collapse = ", "), "\n",
    "Install them with: install.packages(c(",
    paste(sprintf('"%s"', missing_pkgs), collapse = ", "), "))",
    call. = FALSE
  )
}

suppressPackageStartupMessages({
  library(reshape2)
  library(scales)
  library(lme4)
  library(car)
  library(Hmisc)
  library(performance)
})

# ------------------------------------------------------------------------------
# 2. Helper Functions
# ------------------------------------------------------------------------------

resolve_data_path <- function(candidates) {
  found <- candidates[file.exists(candidates)]
  if (length(found) == 0L) {
    stop(
      "Could not locate FullData.txt. Checked:\n  - ",
      paste(candidates, collapse = "\n  - "),
      call. = FALSE
    )
  }
  found[1L]
}

# Compute population-level (fixed-effects) predicted probabilities and 95% Wald
# confidence intervals for a binomial glmer model.
predict_glmer_wald_ci <- function(model, newdata, fixed_formula, z = 1.96) {
  X    <- model.matrix(fixed_formula, data = newdata)
  beta <- fixef(model)
  V    <- as.matrix(vcov(model))

  eta <- as.numeric(X %*% beta)
  se  <- sqrt(diag(X %*% V %*% t(X)))

  data.frame(
    fit = plogis(eta),
    lwr = plogis(eta - z * se),
    upr = plogis(eta + z * se)
  )
}

# Vectorized Wilson 95% confidence intervals for binomial proportions.
wilson_ci <- function(successes, totals) {
  bounds <- vapply(
    seq_along(successes),
    function(i) as.numeric(prop.test(successes[i], totals[i])$conf.int),
    numeric(2)
  )
  data.frame(
    prop = successes / totals,
    lwr  = bounds[1L, ],
    upr  = bounds[2L, ]
  )
}

# Render a base R plot either to a high-resolution PNG file or the active device.
render_plot <- function(filename, draw_fn, save_plots = SAVE_PLOTS,
                        dir = FIGURES_DIR, width = 9, height = 6, res = 300) {
  if (isTRUE(save_plots)) {
    if (!dir.exists(dir)) dir.create(dir, recursive = TRUE)
    out_path <- file.path(dir, filename)
    png(out_path, width = width, height = height, units = "in", res = res)
    on.exit(dev.off(), add = TRUE)
    draw_fn()
    message("Saved figure: ", out_path)
  } else {
    draw_fn()
  }
}

# ------------------------------------------------------------------------------
# 3. Data Loading, Filtering & Feature Engineering
# ------------------------------------------------------------------------------

data_path <- resolve_data_path(DATA_CANDIDATES)
message("Loading dataset from: ", data_path)

raw_data <- read.table(
  data_path,
  header           = TRUE,
  sep              = "\t",
  stringsAsFactors = TRUE
)

# Set explicit factor reference levels:
#   DepVar:  TO (0) vs. BARE (1, modeled outcome)
#   Variety: AmE (reference) vs. BrE
#   Horror:  NotoBefore (reference) vs. YestoBefore
raw_data$DepVar  <- factor(raw_data$DepVar,  levels = c("TO", "BARE"))
raw_data$Variety <- factor(raw_data$Variety, levels = c("AmE", "BrE"))
raw_data$Horror  <- factor(raw_data$Horror,  levels = c("NotoBefore", "YestoBefore"))
raw_data$Mode    <- factor(raw_data$Mode,    levels = c("Spoken", "Written"))

# Exclude the fixed idiom construction "not help but" (bare complement,
# no object, distance = 1, negative polarity), which is outside the scope of
# the syntactic alternation under study.
is_not_help_but <- raw_data$DepVar == "BARE" &
  raw_data$ObjPresence == "NO" &
  raw_data$Distance == 1 &
  raw_data$Polarity == "NEG"

data <- droplevels(raw_data[!is_not_help_but, ])

# Standardize Year for numerical stability in mixed-effects estimation
mean_year        <- mean(data$Year)
sd_year          <- sd(data$Year)
data$Year_scaled <- (data$Year - mean_year) / sd_year

# Collapse Penn Treebank verb tags to four readable morphological forms
morph_map <- c(
  VB  = "help",
  VBP = "help",
  VBD = "helped",
  VBN = "helped",
  VBG = "helping",
  VBZ = "helps"
)
data$MorphForm <- factor(
  unname(morph_map[as.character(data$Inflection)]),
  levels = c("help", "helped", "helping", "helps")
)

# Dataset summary (Paper Section 3.2)
cat("\n=== Dataset Summary ===\n")
cat(sprintf("Total examples (after filtering): %s\n", format(nrow(data), big.mark = ",")))
cat(sprintf("Excluded 'not help but' tokens:   %s\n", format(sum(is_not_help_but), big.mark = ",")))
cat(sprintf("Year range:                       %d-%d (mean = %.2f, SD = %.2f)\n",
            min(data$Year), max(data$Year), mean_year, sd_year))
cat(sprintf("Corpora:                          %d\n", nlevels(data$Corpus)))
cat(sprintf("Nested texts (Text:Corpus):       %s\n",
            format(length(unique(interaction(data$Corpus, data$Text, drop = TRUE))), big.mark = ",")))

cat("\nCounts by Variety x Infinitive Type:\n")
variety_depvar <- xtabs(~ Variety + DepVar, data = data)
print(addmargins(variety_depvar))

cat("\nCounts by Mode:\n")
print(table(data$Mode))

cat("\nEarliest bare-infinitive examples by Variety (Section 4.2):\n")
bare_data <- data[data$DepVar == "BARE", ]
earliest_bare <- do.call(rbind, lapply(split(bare_data, bare_data$Variety), function(df) {
  df[df$Year == min(df$Year, na.rm = TRUE), c("Variety", "Year", "Corpus", "Text", "Horror", "Inflection")]
}))
print(earliest_bare, row.names = FALSE)

cat("\nLatest to-infinitive years by Variety (Section 4.1):\n")
to_data <- data[data$DepVar == "TO", ]
latest_to_summary <- do.call(rbind, lapply(split(to_data, to_data$Variety), function(df) {
  max_yr <- max(df$Year, na.rm = TRUE)
  data.frame(
    Variety    = df$Variety[1L],
    LatestYear = max_yr,
    N_Tokens   = sum(df$Year == max_yr),
    Corpora    = paste(unique(as.character(df$Corpus[df$Year == max_yr])), collapse = ", ")
  )
}))
print(latest_to_summary, row.names = FALSE)

# ------------------------------------------------------------------------------
# 4. Main Mixed-Effects Logistic Regression & Diagnostics (Sec. 4.1, Table 1)
# ------------------------------------------------------------------------------

cat("\n=== Fitting Main Mixed-Effects Logistic Regression (Table 1) ===\n")
m_main <- glmer(
  DepVar ~ Year_scaled * Variety + (1 | Corpus/Text),
  data   = data,
  family = binomial
)

print(summary(m_main))

# Null (intercept-only) model with matching random-effects structure for null deviance
m_null <- glmer(
  DepVar ~ 1 + (1 | Corpus/Text),
  data   = data,
  family = binomial
)

# Model diagnostics reported in Table 1
vif_vals <- car::vif(m_main)
r2_vals  <- performance::r2_nakagawa(m_main)
c_index  <- Hmisc::somers2(fitted(m_main), as.numeric(data$DepVar) - 1)
icc_all  <- performance::icc(m_main)
icc_grp  <- performance::icc(m_main, by_group = TRUE)

null_neg2ll  <- -2 * as.numeric(logLik(m_null))
resid_neg2ll <- -2 * as.numeric(logLik(m_main))

cat("\n=== Table 1 Model Diagnostics ===\n")
cat("Variance Inflation Factors (VIF):\n")
print(round(vif_vals, 3))

cat("\nNakagawa & Schielzeth Pseudo-R2:\n")
print(r2_vals)

cat(sprintf("\nConcordance Index (C): %.3f (Dxy = %.3f)\n", c_index["C"], c_index["Dxy"]))

cat("\nIntraclass Correlation Coefficient (ICC):\n")
print(icc_all)
print(icc_grp)

cat("\nInformation Criteria & Deviance (-2 * logLik):\n")
cat(sprintf("  AIC:               %.1f\n", AIC(m_main)))
cat(sprintf("  BIC:               %.1f\n", BIC(m_main)))
cat(sprintf("  Null deviance:     %.1f (df.resid = %d)\n", null_neg2ll,  df.residual(m_null)))
cat(sprintf("  Residual deviance: %.1f (df.resid = %d)\n", resid_neg2ll, df.residual(m_main)))

# Population-level 2014 predictions (Paper Section 4.1: ~92% AmE, ~56% BrE)
pred_2014_grid <- data.frame(
  Year        = c(2014, 2014),
  Variety     = factor(c("AmE", "BrE"), levels = levels(data$Variety)),
  Year_scaled = (2014 - mean_year) / sd_year
)
pred_2014 <- cbind(
  pred_2014_grid[, c("Year", "Variety")],
  predict_glmer_wald_ci(m_main, pred_2014_grid, ~ Year_scaled * Variety)
)
cat("\nPopulation-level predicted bare-infinitive probability in 2014:\n")
print(pred_2014, row.names = FALSE)

# Optional slow CIs: profile likelihood CIs for random-effect variances and
# bootstrapped 95% CI for unadjusted ICC (reported in Table 1).
if (isTRUE(RUN_SLOW_CIS)) {
  cat("\n=== Computing Profile Likelihood CIs & Bootstrapped ICC CI ===\n")
  profile_cis <- confint(m_main)
  print(profile_cis)

  # Convert SD confidence bounds (.sig01 = Text:Corpus, .sig02 = Corpus) to variance scale
  re_var_cis <- profile_cis[c(".sig01", ".sig02"), , drop = FALSE]^2
  rownames(re_var_cis) <- c("Text:Corpus (Variance)", "Corpus (Variance)")
  cat("\nRandom-effects variance 95% profile CIs:\n")
  print(round(re_var_cis, 3))

  icc_boot <- performance::icc(m_main, by_group = FALSE, ci = 0.95, iterations = 100)
  cat("\nBootstrapped Unadjusted ICC (95% CI):\n")
  print(icc_boot)
} else {
  message("Skipping slow profile/bootstrap CIs (set RUN_SLOW_CIS <- TRUE to compute).")
}

# ------------------------------------------------------------------------------
# 5. Figure 1: Bare-Infinitive Proportion Across Time by Variety (Paper Fig. 1)
# ------------------------------------------------------------------------------

text_year_summary <- dcast(
  data,
  Year + Variety + Text ~ DepVar,
  value.var     = "Hit",
  fun.aggregate = length
)
text_year_summary$Total    <- text_year_summary$TO + text_year_summary$BARE
text_year_summary$PropBare <- text_year_summary$BARE / text_year_summary$Total

year_seq <- seq(min(data$Year), max(data$Year), length.out = 200)

pred_fig1 <- do.call(rbind, lapply(levels(data$Variety), function(v) {
  grid <- data.frame(
    Year        = year_seq,
    Variety     = factor(v, levels = levels(data$Variety)),
    Year_scaled = (year_seq - mean_year) / sd_year
  )
  cbind(grid, predict_glmer_wald_ci(m_main, grid, ~ Year_scaled * Variety))
}))

draw_fig1 <- function() {
  old_par <- par(no.readonly = TRUE)
  on.exit(par(old_par), add = TRUE)
  par(mar = c(4.5, 4.5, 1.5, 1.5))

  ame_pts <- text_year_summary[text_year_summary$Variety == "AmE", ]
  bre_pts <- text_year_summary[text_year_summary$Variety == "BrE", ]

  plot(
    PropBare ~ Year,
    data = ame_pts,
    xlab = "Year",
    ylab = "Proportion of bare (vs. 'to') infinitive after 'help'",
    xlim = range(text_year_summary$Year),
    ylim = c(0, 1),
    cex  = sqrt(ame_pts$Total) / 4,
    pch  = 16,
    col  = alpha(COL_AME, 0.5)
  )

  points(
    PropBare ~ Year,
    data = bre_pts,
    cex  = sqrt(bre_pts$Total) / 4,
    pch  = 16,
    col  = alpha(COL_BRE, 0.5)
  )

  for (v in levels(data$Variety)) {
    sub <- pred_fig1[pred_fig1$Variety == v, ]
    col_line <- if (v == "AmE") alpha(COL_AME_DARK, 0.85) else alpha(COL_BRE_DARK, 0.85)
    col_fill <- if (v == "AmE") alpha(COL_AME, 0.22)      else alpha(COL_BRE, 0.22)

    polygon(
      c(sub$Year, rev(sub$Year)),
      c(sub$lwr,  rev(sub$upr)),
      border = NA,
      col    = col_fill
    )
    lines(sub$Year, sub$fit, lwd = 2, col = col_line)
  }

  fmt <- function(x) format(as.integer(x), big.mark = ",")
  legend(
    "topleft",
    inset = 0.04,
    legend = c(
      sprintf("AmE: n=%s",    fmt(sum(variety_depvar["AmE", ]))),
      sprintf("  ('to': n=%s)", fmt(variety_depvar["AmE", "TO"])),
      sprintf("  (bare: n=%s)", fmt(variety_depvar["AmE", "BARE"])),
      sprintf("BrE: n=%s",    fmt(sum(variety_depvar["BrE", ]))),
      sprintf("  ('to': n=%s)", fmt(variety_depvar["BrE", "TO"])),
      sprintf("  (bare: n=%s)", fmt(variety_depvar["BrE", "BARE"]))
    ),
    col = c(alpha(COL_AME_DARK, 0.85), NA, NA, alpha(COL_BRE_DARK, 0.85), NA, NA),
    pch = c(16, NA, NA, 16, NA, NA),
    bg  = "white",
    cex = 0.85
  )

  legend(
    "top",
    inset  = 0.04,
    legend = c("5 tokens", "10 tokens", "50 tokens"),
    pch    = 21,
    pt.cex = sqrt(c(5, 10, 50)) / 4,
    col    = "black",
    bg     = "white",
    cex    = 0.85
  )
}

render_plot("fig1_diachronic_variety.png", draw_fig1)

# ------------------------------------------------------------------------------
# 6. Variety and Horror Aequi (Paper Section 4.2 & Figure 2)
# ------------------------------------------------------------------------------

cat("\n=== Fitting Horror Aequi x Variety Mixed-Effects Model (Figure 2) ===\n")
horror_summary <- dcast(
  data,
  Horror + Variety + Text ~ DepVar,
  value.var     = "Hit",
  fun.aggregate = length
)
horror_summary$Total    <- horror_summary$TO + horror_summary$BARE
horror_summary$PropBare <- horror_summary$BARE / horror_summary$Total
horror_summary$x_pos    <- as.numeric(horror_summary$Horror) +
  ifelse(horror_summary$Variety == "AmE", -0.15, 0.15)

m_horror_strip <- glmer(
  cbind(BARE, TO) ~ Horror * Variety + (1 | Text),
  data   = horror_summary,
  family = binomial
)
print(summary(m_horror_strip))

pred_horror_grid <- expand.grid(
  Horror  = factor(levels(horror_summary$Horror),  levels = levels(horror_summary$Horror)),
  Variety = factor(levels(horror_summary$Variety), levels = levels(horror_summary$Variety))
)
pred_horror <- cbind(
  pred_horror_grid,
  predict_glmer_wald_ci(m_horror_strip, pred_horror_grid, ~ Horror * Variety)
)
pred_horror$x_pos <- as.numeric(pred_horror$Horror) +
  ifelse(pred_horror$Variety == "AmE", -0.15, 0.15)

baseline_prob <- pred_horror$fit[
  pred_horror$Horror == "NotoBefore" & pred_horror$Variety == "AmE"
]

draw_fig2 <- function() {
  old_par <- par(no.readonly = TRUE)
  on.exit(par(old_par), add = TRUE)
  par(mar = c(4.5, 4.5, 2.0, 11.5), xpd = TRUE)

  set.seed(42) # Reproducible horizontal jitter for strip plot
  x_jittered <- jitter(horror_summary$x_pos, amount = 0.10)

  plot(
    x_jittered,
    horror_summary$PropBare,
    xlab = "Horror Aequi",
    ylab = "Proportion of bare (vs. 'to') infinitive after 'help'",
    xlim = c(0.5, 2.5),
    ylim = c(0, 1),
    cex  = sqrt(horror_summary$Total) / 4,
    pch  = 16,
    col  = alpha(ifelse(horror_summary$Variety == "AmE", COL_AME, COL_BRE), 0.45),
    xaxt = "n"
  )
  axis(1, at = 1:2, labels = c("No 'to' before", "'To' before"))

  # Baseline reference line (AmE without preceding 'to')
  segments(0.5, baseline_prob, 2.5, baseline_prob, lty = 2, col = "gray45", lwd = 2)

  # Model-estimated probabilities and 95% Wald CI whiskers
  for (i in seq_len(nrow(pred_horror))) {
    x   <- pred_horror$x_pos[i]
    y   <- pred_horror$fit[i]
    lwr <- pred_horror$lwr[i]
    upr <- pred_horror$upr[i]

    segments(x - 0.12, y,   x + 0.12, y,   col = "black", lwd = 2.5)
    segments(x,        lwr, x,        upr, col = "black", lwd = 1.2)
    segments(x - 0.05, lwr, x + 0.05, lwr, col = "black", lwd = 1.2)
    segments(x - 0.05, upr, x + 0.05, upr, col = "black", lwd = 1.2)
  }

  # Legends positioned cleanly in the right margin
  legend(
    x      = 2.62,
    y      = 1.00,
    legend = c("1 token", "3 tokens", "10 tokens"),
    col    = "black",
    pch    = 16,
    pt.cex = sqrt(c(1, 3, 10)) / 4,
    title  = "Text size",
    bg     = "white",
    cex    = 0.85
  )

  legend(
    x      = 2.62,
    y      = 0.70,
    legend = c("AmE", "BrE"),
    col    = c(COL_AME, COL_BRE),
    pch    = 16,
    title  = "Variety",
    bg     = "white",
    cex    = 0.85
  )

  legend(
    x      = 2.62,
    y      = 0.44,
    legend = c("Model est. (95% CI)", "AmE baseline"),
    lty    = c(1, 2),
    lwd    = c(2.5, 2),
    col    = c("black", "gray45"),
    bg     = "white",
    cex    = 0.85
  )
}

render_plot("fig2_variety_horror_aequi.png", draw_fig2, width = 10, height = 6)

# ------------------------------------------------------------------------------
# 7. Variety, Inflection, and Mode (Paper Section 4.3 & Figure 3)
# ------------------------------------------------------------------------------

inflection_summary <- dcast(
  data,
  MorphForm + Variety + Mode ~ DepVar,
  value.var     = "Hit",
  fun.aggregate = length
)
inflection_summary$Total <- inflection_summary$TO + inflection_summary$BARE
inflection_summary <- cbind(
  inflection_summary,
  wilson_ci(inflection_summary$TO, inflection_summary$Total)
)

cat("\n=== Observed To-Infinitive Proportions by Inflection, Variety, and Mode ===\n")
print(inflection_summary, row.names = FALSE)

draw_fig3 <- function() {
  old_par <- par(no.readonly = TRUE)
  on.exit(par(old_par), add = TRUE)
  par(mar = c(4.5, 4.5, 2.5, 1.5))

  x_ame <- c(0.5, 1.0, 1.5, 2.0)
  x_bre <- c(3.0, 3.5, 4.0, 4.5)
  forms <- levels(data$MorphForm)

  plot(
    1, 1,
    type = "n",
    xlim = c(0.35, 4.65),
    ylim = c(0, 1),
    xlab = "Morphological Form of 'help'",
    ylab = "Probability of to-infinitive",
    xaxt = "n"
  )

  grid(nx = NA, ny = NULL, lty = "dotted", col = "lightgray")
  abline(v = 2.5, lwd = 1.8)
  mtext(c("Variety = AmE", "Variety = BrE"), at = c(1.25, 3.75), line = 0.6, side = 3, font = 2)
  axis(1, at = c(x_ame, x_bre), labels = rep(forms, 2))

  series_specs <- list(
    list(variety = "AmE", mode = "Spoken",  x = x_ame, col = COL_AME),
    list(variety = "AmE", mode = "Written", x = x_ame, col = COL_AME_WRIT),
    list(variety = "BrE", mode = "Spoken",  x = x_bre, col = COL_BRE),
    list(variety = "BrE", mode = "Written", x = x_bre, col = COL_BRE_WRIT)
  )

  for (spec in series_specs) {
    sub <- inflection_summary[
      inflection_summary$Variety == spec$variety &
        inflection_summary$Mode == spec$mode,
    ]
    sub <- sub[match(forms, sub$MorphForm), ]

    lines(spec$x, sub$prop, col = spec$col, lwd = 2)
    points(spec$x, sub$prop, pch = 21, bg = "white", col = spec$col, lwd = 2)
    arrows(
      spec$x, sub$lwr, spec$x, sub$upr,
      angle = 90, code = 3, length = 0.05,
      col = spec$col, lwd = 1.5
    )
  }

  legend(
    "topleft",
    inset  = 0.04,
    legend = c("Spoken (AmE)", "Written (AmE)"),
    col    = c(COL_AME, COL_AME_WRIT),
    pch    = 16,
    lwd    = 2,
    bg     = "white",
    cex    = 0.85
  )

  legend(
    "bottomright",
    inset  = 0.04,
    legend = c("Spoken (BrE)", "Written (BrE)"),
    col    = c(COL_BRE, COL_BRE_WRIT),
    pch    = 16,
    lwd    = 2,
    bg     = "white",
    cex    = 0.85
  )
}

render_plot("fig3_variety_inflection_mode.png", draw_fig3)

# ------------------------------------------------------------------------------
# 8. Optional: Full Nested Model Comparisons (Paper Sections 4.2 & 4.3)
# ------------------------------------------------------------------------------

if (isTRUE(RUN_MODEL_COMPARISONS)) {
  cat("\n=== Nested Likelihood-Ratio Tests: Horror Aequi & Inflection ===\n")

  m_horror <- glmer(
    DepVar ~ Year_scaled * Variety + Horror + (1 | Corpus/Text),
    data   = data,
    family = binomial
  )
  m_horror_int <- glmer(
    DepVar ~ Year_scaled * Variety + Horror * Variety + (1 | Corpus/Text),
    data   = data,
    family = binomial
  )
  cat("\nLRT: Base vs. +Horror vs. +Horror*Variety (Section 4.2):\n")
  print(anova(m_main, m_horror, m_horror_int, test = "Chisq"))

  m_inflection <- glmer(
    DepVar ~ Year_scaled * Variety + Inflection + (1 | Corpus/Text),
    data   = data,
    family = binomial
  )
  m_inflection_int <- glmer(
    DepVar ~ Year_scaled * Variety + Inflection * Variety + (1 | Corpus/Text),
    data   = data,
    family = binomial
  )
  cat("\nLRT: Base vs. +Inflection vs. +Inflection*Variety (Section 4.3):\n")
  print(anova(m_main, m_inflection, m_inflection_int, test = "Chisq"))
} else {
  message("Skipping full nested LRT model comparisons (set RUN_MODEL_COMPARISONS <- TRUE to run).")
}

cat("\nAnalysis complete.\n")
