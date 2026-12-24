import LowerBounds.Reject.Talk.Calls.Held.Witness.Nine
import LowerBounds.Reject.Talk.Calls.Held.Main
/-! # The witness beside the bound

In this witness each sum has one term that is not zero, and no call reads what its parties hold. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory
open scoped ENNReal

/-- Seventeen parties with eight pair calls that hold the terms meet the premises for any distribution of ML-DSA-65
challenges, and pass between once in 250 and once in 66 attempts. -/
theorem witness {D : Type} [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ)
    (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Held 17 11 256 1 D ℝ Bool (Fin 8) ℝ, P.data = data ∧ (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧
      (∀ b j, j ∈ P.parties b ↔ j.val / 2 = b.val) ∧ (∀ b r, P.callShare b r = 1 / 9) ∧
      (∀ j r, P.share j r = if j = 16 then 1 / 9 else 0) ∧ (∀ b, P.callSpread b = hard) ∧
      (∀ j r, P.spread j r = if j = 16 then hard r else 0) ∧ P.Ok ∧ P.Mldsa65 ∧ P.KeyFree (1 / 2 ^ 64) ∧
      1 / ((250 : ℕ) : ℝ≥0∞) ≤ P.pass ∧ P.pass ≤ 1 / 66 := by
  obtain ⟨P, h1, h2, h3, h4, h5, a1, a2, h6, h7, h8, h9, h10, h11⟩ := witness_nine data c hm hc
  exact ⟨P, h1, h2, h3, h4, h5, a1, a2, h6, h7, h8, h11, (attemptsMldsa65 17 D ℝ Bool (Fin 8) ℝ P _ h6 h7 h8 h9).1 h10.ge⟩

/-- The count for 17 parties fails if calls may join members of the set. -/
theorem noEdge_needed : ¬ ∀ P : Held 17 11 256 1 Unit ℝ Bool (Fin 8) ℝ,
    P.Ok → P.Mldsa65 → P.KeyFree (1 / 2 ^ 64) → P.pass ≤ 1 / 60000 := fun h => by
  obtain ⟨P, -, -, -, -, -, -, -, h1, h2, h3, h4, -⟩ :=
    witness (Measure.dirac ()) _ measurable_const fun _ => isChallenge_ones
  have := h4.trans (h P h1 h2 h3)
  norm_num at this

end LowerBounds.Reject.Talk.Held
