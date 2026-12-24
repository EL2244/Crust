import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Tools.Ratio
-- Lemmas of `Common/Tools/Renyi` that the copy in `Ml87/Glaze/Common` leaves out.
/-! # Divergences -/
namespace Common
open scoped ENNReal
variable {β : Type} {a : ℝ}
/-- Order infinity bounds each finite order. -/
theorem RatioLe.renyi_le (ha : 1 < a) {k : ℝ≥0∞} {p p' : PMF β} (h : RatioLe k p p') : renyi a p p' ≤ k ^ (a - 1) := by
  rw [renyi, ← mul_one (k ^ _), ← p.tsum_coe, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases z : p x = 0
  · simp [z, show 0 < a by linarith]
  have z' : p' x ≠ 0 := h.support_subset z
  refine ENNReal.div_le_of_le_mul ?_
  calc p x ^ a = p x ^ (a - 1) * p x := by
        conv_rhs => rw [← ENNReal.rpow_one (p x), ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ z (p.apply_ne_top x)]
        congr 1; ring
    _ ≤ (k * p' x) ^ (a - 1) * p x := mul_le_mul_left (ENNReal.rpow_le_rpow (h x) (by linarith)) _
    _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]; ring
theorem toReal_apply_le_renyi (ha : 1 < a) {p p' : PMF β} {r : ℝ} (r0 : 0 ≤ r) (hR : renyi a p p' ≤ .ofReal r) (x : β) :
    (p x).toReal ≤ r ^ (1 / a) * (p' x).toReal ^ (1 - 1 / a) := by
  have a0 : 0 < a := by linarith
  have i1 := inv_lt_one_of_one_lt₀ ha
  have l := event_le_renyi ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR) {x}
  simp only [PMF.toOuterMeasure_apply_singleton] at l
  have l2 := l.trans (mul_le_mul' (ENNReal.rpow_le_rpow hR (inv_pos.2 a0).le) le_rfl)
  have t : ENNReal.ofReal r ^ a⁻¹ * p' x ^ (1 - a⁻¹) ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (inv_pos.2 a0).le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (p'.apply_ne_top x))
  refine (ENNReal.toReal_mono t l2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal r0, one_div]
end Common
