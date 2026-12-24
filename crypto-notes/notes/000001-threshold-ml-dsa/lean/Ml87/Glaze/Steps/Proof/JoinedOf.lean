import Ml87.Glaze.Steps.Proof.JoinedSpec
import Ml87.Glaze.Steps.Proof.KeyCheck
import Glaze.Proof.Release
import Ml87.Glaze.Steps.Proof.Moment
-- A copy of `Glaze.Proof.JoinedOf`, cut to what is used here, with no constant changed.
/-! # One attempt on the comb in use, given the figures of the comb -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory ProbabilityTheory Real Glaze

lemma rippleBound_le : (2 : ℝ) ^ (-40.5 : ℝ) ≤ 1 / 10 ^ 4 := by
  refine (rpow_le_rpow_of_exponent_le one_le_two (show (-40.5 : ℝ) ≤ -(40 : ℕ) by norm_num)).trans ?_
  rw [rpow_neg two_pos.le, rpow_natCast]
  norm_num

theorem combConvex_of (fig : CombFigures) (convex : LackConvex) : CombConvex := by
  intro s Λ hs
  refine convex 128 combTable s Λ 0.016 (by norm_num) fig.2.1 (by norm_num) (by linarith) ?_
  have h1 : (0.016 : ℝ) ≤ √(s ^ 2 - 0.016 ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have h2 : 1 / √(s ^ 2 - 0.016 ^ 2) ≤ 1 / 0.016 := one_div_le_one_div_of_le (by norm_num) h1
  have h3 : 0 ≤ 1 / √(s ^ 2 - 0.016 ^ 2) := by positivity
  have h4 := fig.2.2.2.trans rippleBound_le
  calc ripple combTable 0.016 * (1 + 1 / √(s ^ 2 - 0.016 ^ 2)) ≤ 1 / 10 ^ 4 * (1 + 1 / √(s ^ 2 - 0.016 ^ 2)) :=
        mul_le_mul_of_nonneg_right h4 (by linarith)
    _ ≤ 1 := by norm_num at h2 ⊢; linarith

end Glaze.Proof
