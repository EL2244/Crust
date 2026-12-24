import LowerBounds.Reject.Talk.Calls.Witness.Basic
import LowerBounds.Reject.Talk.Calls.Main
/-! # The witness with one call of two parties, beside the bound -/
namespace LowerBounds.Reject.Talk
open Finset Common
open scoped ENNReal

/-- At 17 parties a protocol with a call of two parties meets the premises, and passes between once in 1,080,000 and
once in 31,500 attempts. -/
theorem witness_pair_between (D : Type) [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D] (data : PMF D)
    (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (P : Calls 17 11 256 1 D Unit Bool (Fin 16) ℝ) (I : Finset (Fin 17)), P.data = data.toMeasure ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ P.Ok ∧ Mldsa65 P.toSetting ∧
      P.KeyFree (1 / 2 ^ 64) ∧ (∀ j r, P.share j r ≤ 1 / 17) ∧ P.Party 0 0 ∧ P.Party 0 1 ∧ P.NoEdge I ∧ #I = 16 ∧
      1 / ((1080000 : ℕ) : ℝ≥0∞) ≤ P.pass ∧ P.pass ≤ 1 / 31500 := by
  obtain ⟨P, I, e1, e2, h1, h2, h3, h4, h5, h6, h7, h8, -, h9⟩ := witness_pair D data c hc
  exact ⟨P, I, e1, e2, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    (((attempts17 D Unit Bool (Fin 16) ℝ P h1 h2 h3).1 h4).1 I h7).1 h8.ge⟩

end LowerBounds.Reject.Talk
