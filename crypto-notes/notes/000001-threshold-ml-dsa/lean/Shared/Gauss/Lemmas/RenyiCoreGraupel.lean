import Shared.Gauss.Lemmas.RenyiDefsGraupel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Shared.MldsaGraupel.Renyi

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

def Dom (a : ℝ) (c : ℝ≥0∞) (P Q : Measure α) : Prop :=
  ∀ G : α → ℝ≥0∞, Measurable G →
    ∫⁻ x, G x ∂P ≤ c ^ (1 / a) * (∫⁻ x, G x ^ (a / (a - 1)) ∂Q) ^ ((a - 1) / a)

theorem conj {a : ℝ} (ha : 1 < a) : a.HolderConjugate (a / (a - 1)) :=
  (Real.holderConjugate_iff_eq_conjExponent ha).2 rfl

theorem S_of_ac {a : ℝ} {P Q : Measure α} (h : P ≪ Q) :
    S a P Q = ∫⁻ x, (P.rnDeriv Q x) ^ a ∂Q := by
  unfold S; rw [if_pos h]

theorem S_of_not_ac {a : ℝ} {P Q : Measure α} (h : ¬ P ≪ Q) : S a P Q = ∞ := by
  unfold S; rw [if_neg h]

theorem ac_of_S_ne_top {a : ℝ} {P Q : Measure α} (h : S a P Q ≠ ∞) : P ≪ Q := by
  by_contra hn; exact h (S_of_not_ac hn)

theorem dom_of_ac {a : ℝ} (ha : 1 < a) {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q]
    (h : P ≪ Q) : Dom a (S a P Q) P Q := by
  intro G hG
  rw [S_of_ac h, ← lintegral_rnDeriv_mul h hG.aemeasurable]
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq Q (conj ha) (P.measurable_rnDeriv Q).aemeasurable
    hG.aemeasurable
  simpa [one_div_div] using this

theorem Dom.mono {a : ℝ} (ha : 1 < a) {c c' : ℝ≥0∞} {P Q : Measure α} (h : Dom a c P Q)
    (hc : c ≤ c') : Dom a c' P Q := by
  intro G hG
  refine (h G hG).trans ?_
  have : 0 ≤ 1 / a := by positivity
  gcongr

theorem dom_of_S_le {a : ℝ} (ha : 1 < a) {P Q : Measure α} [SigmaFinite P] [SigmaFinite Q]
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : S a P Q ≤ c) : Dom a c P Q :=
  (dom_of_ac ha (ac_of_S_ne_top (ne_top_of_le_ne_top hc h))).mono ha h

theorem Dom.event {a : ℝ} (ha : 1 < a) {c : ℝ≥0∞} {P Q : Measure α} (h : Dom a c P Q)
    {E : Set α} (hE : MeasurableSet E) : P E ≤ c ^ (1 / a) * (Q E) ^ ((a - 1) / a) := by
  have h1 := h (E.indicator 1) (measurable_one.indicator hE)
  have hp : 0 < a / (a - 1) := div_pos (by linarith) (by linarith)
  have : (fun x => (E.indicator (1 : α → ℝ≥0∞) x) ^ (a / (a - 1))) = E.indicator 1 := by
    ext x
    by_cases hx : x ∈ E <;> simp [hx, hp]
  rw [this, lintegral_indicator_one hE, lintegral_indicator_one hE] at h1
  exact h1

end Shared.MldsaGraupel.Renyi
