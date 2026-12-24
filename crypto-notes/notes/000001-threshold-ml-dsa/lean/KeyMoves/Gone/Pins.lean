import KeyMoves.Witness.Held

/-! # A pin on the gate of the joined game -/
namespace KeyMoves.Witness
open Common

/-- The party that a call names. -/
def _root_.MoulinTables.Call.by? {p : MoulinTables.Profile} : MoulinTables.Call p → Option p.Party
  | .hold j _ | .take j .. | .list j _ | .step j .. | .reclaim j .. | .close j _ | .spend j _ | .restart j => some j | _ => none
/-- **A held key opens all calls.** If some line holds a working key, and the party that a call names holds it, the call is not barred in the game of `UnforgeableMoved`. `held_first` and `held_loaded` reach
this state at all honest lines. -/
theorem opens_held {T : Sorts} (D : Design T) (w : Working T) (st : State T) (g : ℕ) {p : MoulinTables.Profile} (x : MoulinTables.Call p) (i : ℕ)
    (h : w.Held D st g i) (own : ∀ j : p.Party, x.by? = some j → w.Held D st g (j.val + 1)) : w.Opens D st g x := by
  cases x <;> first | trivial | exact own _ rfl | exact ⟨i, h⟩

end KeyMoves.Witness
