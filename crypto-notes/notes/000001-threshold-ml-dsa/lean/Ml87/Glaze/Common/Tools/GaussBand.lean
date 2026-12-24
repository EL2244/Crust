import Ml87.Glaze.Common.Tools.GaussMeasure
-- A copy of `Common.Tools.GaussBand`, cut to what is used here, with no constant changed.
/-! # Discrete masses against continuous densities -/
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Common.Gauss

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma one_sub_delta_pos {α : ℝ} (hα : 1 ≤ α) : 0 < 1 - delta α := by linarith [delta_lt_one hα]

lemma one_add_delta_pos (α : ℝ) : 0 < 1 + delta α := by linarith [delta_nonneg α]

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

end Common.Gauss
