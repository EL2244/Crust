import LowerBounds.Reject.Masked.Rows.Statement
import LowerBounds.Reject.Masked.Counts.Witness.Controls
/-! # The premises of the counts for smaller groups can be met, and the key-free proof is needed -/
noncomputable section
namespace LowerBounds.Reject.Masked.Rows.Witness
open MeasureTheory
open LowerBounds.Reject.Masked.Counts LowerBounds.Reject.Masked.Witness
open LowerBounds.Reject.Gauss (negacyclic width65)

/-- **Witness.** For each threshold `T` of `N`, any data and ML-DSA-65 challenges, a best sharing meets every premise of
`AnyRows` and `BestRows` on the model and the proof, and each set passes with a positive chance. -/
theorem witness_rows (T N : ℕ) (h1 : 1 ≤ T) (h2 : T ≤ N) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ) (P : Sets N T → Model T 11 256 M D),
      Sharing a ψ ∧ Best ψ ∧ ∀ S, (P S).data = data ∧ (∀ d, (P S).chal d = negacyclic (c d)) ∧
        Signs a ψ 6.3 1.41 S (P S) ∧ 0 < (P S).pass := by
  obtain ⟨M, a, ψ, ha, hb⟩ := exists_best N T h1 h2
  obtain ⟨P, hP⟩ := Even.all_sign h1 data hm hc (parts_of_best N T M h1 a ψ ha hb) 6.3 1.41
  exact ⟨M, a, ψ, P, ha, hb, hP⟩

/-- **Control: the proof must be key-free.** For each threshold, on a best sharing, a test meets all other premises of
`AnyRows` and `BestRows` and always passes. -/
theorem control_rows (T N : ℕ) (h1 : 1 ≤ T) (h2 : T ≤ N) (D : Type) [MeasurableSpace D] (data : Measure D)
    [IsProbabilityMeasure data] (c : D → Fin 256 → ℤ) (hm : Measurable c) (hc : ∀ d, IsChallenge (c d)) :
    ∃ (M : ℕ) (a : Fin M → ℝ) (ψ : Sets N (T - 1) → Fin M → ℝ) (P : Model T 11 256 M D),
      Sharing a ψ ∧ Best ψ ∧ P.Ok 49 ∧ P.key = a ∧ P.width = width65 ∧
        (∀ r, P.spread r = if r.val < 5 then 6.3 else 1.41) ∧ P.pass = 1 := by
  obtain ⟨M, a, ψ, ha, hb⟩ := exists_best N T h1 h2
  have h := Even.idle_ok (T := T) data hm hc a 6.3 1.41
  have hS : Model.Ok (T := T) { Even.idle T data c a 6.3 1.41 with acc := fun _ _ _ => 1 } 49 :=
    ⟨h.1, h.2.1, measurable_const, fun _ _ _ => le_rfl, h.2.2.2.2⟩
  exact ⟨M, a, ψ, _, ha, hb, hS, rfl, rfl, fun _ => rfl, pass_one hS fun _ _ _ => rfl⟩

end LowerBounds.Reject.Masked.Rows.Witness
