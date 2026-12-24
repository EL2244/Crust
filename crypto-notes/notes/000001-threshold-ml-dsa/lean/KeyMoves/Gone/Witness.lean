import KeyMoves.Gone.Statement
import KeyMoves.Witness.Life

/-! # A control on what erasure drops, and a course that ends in `Stands` -/
namespace KeyMoves.Witness
open Finset Function Common

/-- Erasure that keeps the stored sharings. -/
def eraseKeeps : Steps := fun _ D C k x st => match x with
  | .erase p K' R Q => (fun y => (y.1, y.2.put p { y.2.place p with rows := (st.place p).rows })) <$> erase D st p K' R Q
  | x => step D C k x st
/-- **Erasure must drop the rows.** If it keeps them, a place that has erased still holds its point of the first key, and the claim of `GoesWhole` fails. -/
theorem whole_needs_drop : ¬ ClaimIn eraseKeeps fun _ _ st => ∀ p, (st.place p).gone = true → (st.place p).Blank := fun h => by
  obtain ⟨r, e, a, b⟩ : ∃ r ∈ (do let (_, R, _) ← loaded; handOver R).ends (eraseKeeps.beside [4, 14]) table,
      (r.2.1.place 1).gone = true ∧ (r.2.1.place 1).rows.length ≠ 0 := by
    simp only [loaded, mended, moved, born, setUp, toRoots, reshare, toEcho, keyRun, inviteAll_count]
    decide +kernel
  exact b (by rw [h.at_end e 1 a]; rfl)
/-- After the course of `life_true`, with three erasures, `Stands` holds. -/
theorem stands_met : ∃ r ∈ life.ends steps₁ table, Stands D₁ r.2.1 K₀.setting r.1.1 ∧ ∀ p ∈ [1, 2, 3], (r.2.1.place p).gone = true :=
  life_true.imp fun _ ⟨e, _, _, _, g, _, f, c, _⟩ => ⟨e, ⟨f.1, f.2.1, f.2.2.1, c, f.2.2.2⟩, g⟩

end KeyMoves.Witness
