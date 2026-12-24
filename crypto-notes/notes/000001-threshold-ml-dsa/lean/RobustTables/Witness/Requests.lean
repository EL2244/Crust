import RobustTables.Statement.Requests

/-! # The count of requests: what it holds and what it leaves out -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Firm

/-- **Requests are Commit, List and the later messages.** Each is among the `m` other moves. Calls of `H₊` and of the other oracles, reads of known keys, looks at items, showings and disputes are none. -/
theorem requests_are {p : Profile} {X : Firm p} : (∀ x : X.Move, x.Requests → x.Tries = false) ∧
    (∀ j a l n t D k y, (Move.commit (X := X) j a).Requests ∧ (Move.late (X := X) (.call (.list j l) y)).Requests ∧ (Move.late (X := X) (.call (.step j n t D k) y)).Requests) ∧
    (∀ κ l i y z z' a x j n k, ∀ m ∈ [Move.late (X := X) (.call (.plus κ l i) y), .ask z, .late (.ask z'), .keys a, .shown x, .late (.show j n i k)], m.Requests = false) ∧
    ∀ j n h dl ch, (Move.late (X := X) (.dispute j n h dl ch)).Requests = false := by
  refine ⟨fun x h => ?_, fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, by simp [Move.Requests, Hashes], fun _ _ _ _ _ => rfl⟩
  cases x with
  | late x => cases x <;> first | rfl | cases h
  | _ => first | rfl | cases h

end RobustTables.Witness
