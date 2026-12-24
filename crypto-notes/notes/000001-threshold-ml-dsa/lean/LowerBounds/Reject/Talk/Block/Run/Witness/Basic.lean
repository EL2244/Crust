import LowerBounds.Reject.Talk.Block.Run.Main
import LowerBounds.Reject.Talk.Block.Witness.Basic
/-! # The premises on runs can be met -/
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Run
open MeasureTheory
open LowerBounds.Reject.Gauss (Vec)
open scoped ENNReal

/-- An error of `ε` for each passing run is an error of at most `ε` for the run. -/
theorem keyFree_of_block {T R n J M : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]
    {P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg} (hP : P.Ok) {use : Fin T → Fin J → Fin M} {ε : ℝ}
    (h : Block.KeyFree use P ε) : KeyFree use P ε := fun j =>
  let ⟨G, hG, he⟩ := h j
  ⟨G, hG, he.trans (mul_le_mul_right (Plain.pass_le_one hP) _)⟩

/-- At 17 parties, for any distribution of ML-DSA-65 challenges, the run that tries the local cut on one attempt and
ignores the others meets the premises of `Attempts17`. It passes at least once in 1,950,000 runs, and its length comes from
the runs that fail. -/
theorem witness (J : ℕ) (hJ : 60000 ≤ J) {D : Type} [MeasurableSpace D] (data : Measure D) [IsProbabilityMeasure data]
    (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ P : Plain 17 11 256 J D ((Fin J → Vec 11 256) × ℝ) Bool, P.data = data ∧
      (∀ d k, P.chal d k = Gauss.negacyclic (c d)) ∧ P.Ok ∧ Pieces P ∧ Mldsa65 P.toSetting ∧
      KeyFree (fun _ l => l) P (1 / 2 ^ 64) ∧ 1 / ((1950000 : ℕ) : ℝ≥0∞) ≤ P.pass ∧ 26000 ≤ length P := by
  obtain ⟨P, h1, h2, h3, h4, h5, h6, h7, -⟩ := Block.witness J (by omega) data c hm hc
  exact ⟨P, h1, h2, h3, h4, h5, keyFree_of_block h3 h6, h7,
    attempts17 J J D ℝ Bool P _ h3 h4 h5 (keyFree_of_block h3 h6) hJ⟩

end LowerBounds.Reject.Talk.Block.Run
