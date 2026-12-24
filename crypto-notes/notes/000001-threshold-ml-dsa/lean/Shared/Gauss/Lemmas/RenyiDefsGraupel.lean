import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Shared.MldsaGraupel.Renyi

variable {α : Type*} [MeasurableSpace α]

open Classical in
noncomputable def S (a : ℝ) (P Q : Measure α) : ℝ≥0∞ :=
  if P ≪ Q then ∫⁻ x, (P.rnDeriv Q x) ^ a ∂Q else ∞

theorem S_withDensity (a : ℝ) (Q : Measure α) [SigmaFinite Q] {L : α → ℝ≥0∞}
    (hL : Measurable L) : S a (Q.withDensity L) Q = ∫⁻ x, (L x) ^ a ∂Q := by
  unfold S
  rw [if_pos (withDensity_absolutelyContinuous Q L)]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_withDensity Q hL] with x hx
  rw [hx]

theorem S_of_eq_withDensity (a : ℝ) {P Q : Measure α} [SigmaFinite Q] {L : α → ℝ≥0∞}
    (hL : Measurable L) (h : P = Q.withDensity L) : S a P Q = ∫⁻ x, (L x) ^ a ∂Q := by
  rw [h, S_withDensity a Q hL]

end Shared.MldsaGraupel.Renyi
