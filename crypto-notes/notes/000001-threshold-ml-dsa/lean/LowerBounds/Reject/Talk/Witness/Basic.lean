import LowerBounds.Reject.Talk.Witness.Mldsa
import LowerBounds.Reject.Talk.Main
/-! # The witness beside the bound -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory
open scoped ENNReal

/-- At 17 parties, for any distribution of ML-DSA-65 challenges, a plain protocol meets every premise and passes
between once in 1,950,000 and once in 60,000 attempts. -/
theorem witness {D : Type} [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Plain 17 11 256 1 D ℝ Bool, P.data = data ∧ (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ P.Ok ∧
      Mldsa65 P.toSetting ∧ P.KeyFree (1 / 2 ^ 64) ∧ 1 / ((1950000 : ℕ) : ℝ≥0∞) ≤ P.pass ∧ P.pass ≤ 1 / 60000 := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := witness_turns data c hm hc
  exact ⟨_, rfl, fun _ _ => rfl, h1, h2, h3, h4, (attemptsMldsa65 D ℝ Bool).2.2 _ h1 h2 h3⟩

end LowerBounds.Reject.Talk
