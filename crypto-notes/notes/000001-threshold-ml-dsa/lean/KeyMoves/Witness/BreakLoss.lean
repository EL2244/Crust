import KeyMoves.Witness.BreakChains

/-! # Controls on erasure

* `loss_on_few_claims`: `NotLost` fails if a place erases on `f + 1` claims, and one place alone keeps a value.
* `loss_with_no_vote`: it fails if a place erases on the claims of a committee that has not voted, and no place keeps a value.
* `erase_refused`: the step of the model refuses these erasures.

The file `BreakChains` holds the control on the premise on settings. -/
namespace KeyMoves.Witness
open Finset Function Common Loss

/-- **Erasure needs more than `f + 1` claims.** If these serve, the old places erase while one honest place of the new committee holds a row, and the
others lose their runs in a restart. This does not show that `T` claims are the least number that serves. -/
theorem loss_on_few_claims : ¬ ClaimIn (eraseIf true true) fun T D st => ∀ σ G, Premises T D st σ G →
    Kept D st σ G ∨ ∃ p q, p ≠ q ∧ Keeps st p ∧ Keeps st q := fun H => by
  obtain ⟨r, e, a, b, c⟩ := loses_all (f := eraseIf true true) (named := [4, 14, 114]) (P := Premises) (c := few fun x => each [x] id) K.setting [11]
    (all_tables (by decide +kernel))
  refine (H.at_end e _ _ a).elim b fun ⟨p, q, ne, u, v⟩ => ne ?_
  rw [List.mem_singleton.1 (not_not.1 fun n => c p n u), List.mem_singleton.1 (not_not.1 fun n => c q n v)]
/-- **Erasure needs a vote.** If none is asked, two committees erase on the claims of each other, and no place keeps a value. This is one course, and it
does not test the order of votes among three committees. -/
theorem loss_with_no_vote : ¬ ClaimIn (eraseIf false false) fun T D st => ∀ σ G, Premises T D st σ G → Kept D st σ G ∨ ∃ p, Keeps st p := fun H => by
  obtain ⟨r, e, a, b, c⟩ := loses_all (f := eraseIf false false) (named := [4, 14, 114]) (P := Premises) (c := both fun x => each [x] id) K.setting []
    (all_tables (by decide +kernel))
  exact (H.at_end e _ _ a).elim b fun ⟨p, h⟩ => c p nofun h
/-- The step of the model refuses all these erasures, on this table. -/
theorem erase_refused : ((few refuse).ends (model.beside [4, 14, 114]) table).isSome ∧ ((both refuse).ends (model.beside [4, 14, 114]) table).isSome := by
  decide +kernel

end KeyMoves.Witness
