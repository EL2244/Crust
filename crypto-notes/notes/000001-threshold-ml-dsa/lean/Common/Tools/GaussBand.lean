import Common.Tools.GaussMeasure
/-! # Discrete masses against continuous densities

Above the smoothing width `α`, the mass of a discrete Gaussian on `m` coordinates and the continuous density at the same
point have a ratio in `band α m = [(1 + δ)^-m, (1 - δ)^-m]`. -/
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The interval `[(1 + δ)^-m, (1 - δ)^-m]` for `δ = δ(α)`. -/
def band (α : ℝ) (m : ℕ) : Set ℝ := Set.Icc ((1 + delta α) ^ m)⁻¹ ((1 - delta α) ^ m)⁻¹

/-- `m ln((1 + δ)/(1 - δ))`, the logarithm of the largest ratio within the band. -/
noncomputable def logBand (α : ℝ) (m : ℕ) : ℝ := m * Real.log ((1 + delta α) / (1 - delta α))

lemma one_sub_delta_pos {α : ℝ} (hα : 1 ≤ α) : 0 < 1 - delta α := by linarith [delta_lt_one hα]

lemma one_add_delta_pos (α : ℝ) : 0 < 1 + delta α := by linarith [delta_nonneg α]

lemma exp_logBand {α : ℝ} (hα : 1 ≤ α) (m : ℕ) :
    rexp (logBand α m) = (1 + delta α) ^ m / (1 - delta α) ^ m := by
  unfold logBand
  rw [Real.exp_nat_mul, Real.exp_log (div_pos (one_add_delta_pos α) (one_sub_delta_pos hα)), div_pow]

/-- Two values in the band have a ratio of at most `exp (logBand α m)`. -/
theorem band_ratio {α : ℝ} (hα : 1 ≤ α) {m : ℕ} {x y : ℝ} (hx : x ∈ band α m) (hy : y ∈ band α m) :
    x ≤ rexp (logBand α m) * y := by
  have hp := pow_pos (one_add_delta_pos α) m
  have hq := pow_pos (one_sub_delta_pos hα) m
  rw [exp_logBand hα]
  calc x ≤ ((1 - delta α) ^ m)⁻¹ := hx.2
    _ = (1 + delta α) ^ m / (1 - delta α) ^ m * ((1 + delta α) ^ m)⁻¹ := by field_simp
    _ ≤ (1 + delta α) ^ m / (1 - delta α) ^ m * y := by
        have := hy.1
        gcongr

lemma logBand_nonneg {α : ℝ} (hα : 1 ≤ α) (m : ℕ) : 0 ≤ logBand α m := by
  unfold logBand
  refine mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg ?_)
  rw [le_div_iff₀ (one_sub_delta_pos hα)]
  linarith [delta_nonneg α]

/-- The band widens with the number of coordinates. -/
theorem logBand_mono {α : ℝ} (hα : 1 ≤ α) {m' m : ℕ} (h : m' ≤ m) : logBand α m' ≤ logBand α m := by
  have h1 := logBand_nonneg hα 1
  unfold logBand at *
  have : (m' : ℝ) ≤ m := by exact_mod_cast h
  simp only [Nat.cast_one, one_mul] at h1
  exact mul_le_mul_of_nonneg_right this h1

lemma logBand_le {α : ℝ} (hα : 1 ≤ α) (m : ℕ) : logBand α m ≤ m * (2 * delta α / (1 - delta α)) := by
  unfold logBand
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  have hq := one_sub_delta_pos hα
  have := Real.log_le_sub_one_of_pos (div_pos (one_add_delta_pos α) hq)
  have e : (1 + delta α) / (1 - delta α) - 1 = 2 * delta α / (1 - delta α) := by
    field_simp; ring
  linarith

lemma logBand_le_rpow {α k : ℝ} (hα : 1 ≤ α) (hk : 20 ≤ k) (hd : delta α ≤ (2 : ℝ) ^ (-k)) :
    logBand α 2816 ≤ (2 : ℝ) ^ (-(k - 12.49)) := by
  have h20 : (2 : ℝ) ^ (-k) ≤ 1 / 10000 := by
    calc (2 : ℝ) ^ (-k) ≤ (2 : ℝ) ^ (-(20 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = ((2 : ℝ) ^ (20 : ℕ))⁻¹ := by
          rw [Real.rpow_neg (by norm_num)]; norm_num
      _ ≤ 1 / 10000 := by norm_num
  have hq := one_sub_delta_pos hα
  have h0 := delta_nonneg α
  have h1 : 2 * delta α / (1 - delta α) ≤ 2.001 * delta α := by
    rw [div_le_iff₀ hq]; nlinarith
  have h2 : (5635 : ℝ) ≤ (2 : ℝ) ^ (12.49 : ℝ) := by
    have e : (2 : ℝ) ^ (12.49 : ℝ) = (2 : ℝ) ^ (12 : ℕ) * rexp (Real.log 2 * 0.49) := by
      rw [← Real.rpow_def_of_pos (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_add (by norm_num)]
      norm_num
    have hl := Real.log_two_gt_d9
    have h3 := Real.quadratic_le_exp_of_nonneg (x := Real.log 2 * 0.49) (by positivity)
    rw [e]
    nlinarith
  have hpos : 0 < (2 : ℝ) ^ (-k) := by positivity
  calc logBand α 2816 ≤ (2816 : ℕ) * (2 * delta α / (1 - delta α)) := logBand_le hα _
    _ ≤ 5635 * (2 : ℝ) ^ (-k) := by push_cast; nlinarith
    _ ≤ (2 : ℝ) ^ (12.49 : ℝ) * (2 : ℝ) ^ (-k) := by gcongr
    _ = (2 : ℝ) ^ (-(k - 12.49)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- At width 2 and 2,816 coordinates the logarithm is at most `2^-100.4`. -/
theorem logBand_two_le : logBand 2 2816 ≤ (2 : ℝ) ^ (-(100.4 : ℝ)) :=
  (logBand_le_rpow (by norm_num) (by norm_num) delta_two_le).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

/-- At width 3 and 2,816 coordinates the logarithm is at most `2^-242.8`. -/
theorem logBand_three_le : logBand 3 2816 ≤ (2 : ℝ) ^ (-(242.8 : ℝ)) := by
  have h : delta 3 ≤ (2 : ℝ) ^ (-(255.29 : ℝ)) := by
    have h1 := pi_sq_gt
    have h2 := Real.log_two_lt_d9
    apply delta_le_rpow (by norm_num) <;> nlinarith
  exact (logBand_le_rpow (by norm_num) (by norm_num) h).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

/-- One coordinate: the discrete mass is within `1/(1 ± δ(α))` of the density. -/
lemma dpm_mem {α s : ℝ} (hα : 1 ≤ α) (hs : α ≤ s) (u : ℝ) (j : ℤ) :
    (1 + delta α)⁻¹ * phi1 s (j - u) ≤ dpm s u j ∧ dpm s u j ≤ (1 - delta α)⁻¹ * phi1 s (j - u) := by
  have hα0 : 0 < α := by linarith
  have hs0 : 0 < s := by linarith
  have h := theta_mem hα0 hs u
  have hp := one_add_delta_pos α
  have hq := one_sub_delta_pos hα
  have hc : 0 < s * √(2 * π) := by positivity
  have hr := rho_pos s (j - u)
  have ht := theta_pos hs0 u
  unfold dpm phi1
  constructor
  · calc (1 + delta α)⁻¹ * (rho s (j - u) / (s * √(2 * π)))
        = rho s (j - u) / (s * √(2 * π) * (1 + delta α)) := by field_simp
      _ ≤ rho s (j - u) / theta s u := by gcongr; exact h.2
  · calc rho s (j - u) / theta s u ≤ rho s (j - u) / (s * √(2 * π) * (1 - delta α)) := by
          gcongr; exact h.1
      _ = (1 - delta α)⁻¹ * (rho s (j - u) / (s * √(2 * π))) := by field_simp

lemma prod_dpm_mem {α : ℝ} {s : ι → ℝ} (hα : 1 ≤ α) (hs : ∀ i, α ≤ s i) (μ : ι → ℝ) (z : ι → ℤ) :
    ((1 + delta α) ^ Fintype.card ι)⁻¹ * phi s (fun i => z i - μ i) ≤ ∏ i, dpm (s i) (μ i) (z i) ∧
    ∏ i, dpm (s i) (μ i) (z i) ≤ ((1 - delta α) ^ Fintype.card ι)⁻¹ * phi s (fun i => z i - μ i) := by
  have hs0 : ∀ i, 0 < s i := fun i => by linarith [hs i]
  have hp := one_add_delta_pos α
  unfold phi
  rw [← inv_pow, ← inv_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_const,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact ⟨Finset.prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.mpr hp).le (phi1_pos (hs0 i) _).le)
      fun i _ => (dpm_mem hα (hs i) _ _).1,
    Finset.prod_le_prod₀ (fun i _ => dpm_nonneg _ _ _) fun i _ => (dpm_mem hα (hs i) _ _).2⟩

/-- The mass of `D s μ` over the density of `N μ (diag s²)` lies in the band, if each width is at least `α`. -/
theorem discrete_ratio {α : ℝ} {s : ι → ℝ} (hα : 1 ≤ α) (hs : ∀ i, α ≤ s i) (μ : E ι) (z : ι → ℤ) :
    (D s μ.ofLp).real {z} / phi s (intE z - μ).ofLp ∈ band α (Fintype.card ι) := by
  have hs0 : ∀ i, 0 < s i := fun i => by linarith [hs i]
  have h := prod_dpm_mem hα hs μ.ofLp z
  have hφ : 0 < phi s (intE z - μ).ofLp := phi_pos hs0 _
  rw [D_real_singleton]
  exact ⟨(le_div_iff₀ hφ).mpr h.1, (div_le_iff₀ hφ).mpr h.2⟩

end Common.Gauss
