import Ml87.Glaze.Common.Tools.GaussBand
-- A copy of `Common.Tools.GaussBand`, cut to what is used here.
/-! # Discrete masses against continuous densities -/
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `m ln((1 + δ)/(1 - δ))`, the logarithm of the largest ratio within the band. -/
noncomputable def logBand (α : ℝ) (m : ℕ) : ℝ := m * Real.log ((1 + delta α) / (1 - delta α))

lemma exp_logBand {α : ℝ} (hα : 1 ≤ α) (m : ℕ) :
    rexp (logBand α m) = (1 + delta α) ^ m / (1 - delta α) ^ m := by
  unfold logBand
  rw [Real.exp_nat_mul, Real.exp_log (div_pos (one_add_delta_pos α) (one_sub_delta_pos hα)), div_pow]

lemma logBand_le {α : ℝ} (hα : 1 ≤ α) (m : ℕ) : logBand α m ≤ m * (2 * delta α / (1 - delta α)) := by
  unfold logBand
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  have hq := one_sub_delta_pos hα
  have := Real.log_le_sub_one_of_pos (div_pos (one_add_delta_pos α) hq)
  have e : (1 + delta α) / (1 - delta α) - 1 = 2 * delta α / (1 - delta α) := by
    field_simp; ring
  linarith

lemma logBand_le_rpow {α k : ℝ} (hα : 1 ≤ α) (hk : 20 ≤ k) (hd : delta α ≤ (2 : ℝ) ^ (-k)) :
    logBand α 3840 ≤ (2 : ℝ) ^ (-(k - 13)) := by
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
  have h2 : (7684 : ℝ) ≤ (2 : ℝ) ^ (13 : ℝ) := by norm_num
  have hpos : 0 < (2 : ℝ) ^ (-k) := by positivity
  calc logBand α 3840 ≤ (3840 : ℕ) * (2 * delta α / (1 - delta α)) := logBand_le hα _
    _ ≤ 7684 * (2 : ℝ) ^ (-k) := by push_cast; nlinarith
    _ ≤ (2 : ℝ) ^ (13 : ℝ) * (2 : ℝ) ^ (-k) := by gcongr
    _ = (2 : ℝ) ^ (-(k - 13)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- At width 2 and 3,840 coordinates the logarithm is at most `2^-99.8`. -/
theorem logBand_two_le : logBand 2 3840 ≤ (2 : ℝ) ^ (-(99.8 : ℝ)) :=
  (logBand_le_rpow (by norm_num) (by norm_num) delta_two_le).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

/-- At width 3 and 3,840 coordinates the logarithm is at most `2^-242.2`. -/
theorem logBand_three_le : logBand 3 3840 ≤ (2 : ℝ) ^ (-(242.2 : ℝ)) := by
  have h : delta 3 ≤ (2 : ℝ) ^ (-(255.29 : ℝ)) := by
    have h1 := pi_sq_gt
    have h2 := Real.log_two_lt_d9
    apply delta_le_rpow (by norm_num) <;> nlinarith
  exact (logBand_le_rpow (by norm_num) (by norm_num) h).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

end Common.Gauss
