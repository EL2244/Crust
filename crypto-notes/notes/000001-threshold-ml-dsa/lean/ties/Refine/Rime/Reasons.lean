import Refine.Rime.Proof.Top
import Refine.Rime.Witness.ToldSign
/-! # Rime's bounds for the code, where a call that refuses says why -/
namespace Rime.Tie
private theorem free [Form] (h : Form.bound = false) : Refines := have : Free := ⟨h⟩; refines_calls
/-- A win against the code that shows its reasons is a win in the model's game with reasons, so the bounds of that game hold. -/
theorem withReasons : ∀ [Form], Form.bound = false → Told.Claim := fun h => have : Free := ⟨h⟩; Told.claim refines_calls
/-- Controls that read a reason win the static and the adaptive game, a run names a party on its signed entry, Recover refuses
after it opened its box, and Sign names the coordinator at some state, which the proof writes by hand and no play reaches. -/
theorem reasonSeen : Witness.Told.Wins ∧ Witness.Told.Seizes ∧ Witness.Told.Names ∧ Witness.Told.Secret.Runs ∧
    Witness.Whole.AtSign.Blamed :=
  ⟨Witness.Told.wins (@free Witness.Forges.mode rfl), Witness.Told.seizes (@free Witness.Forges.mode rfl),
    Witness.Told.named (@free Witness.Forges.mode rfl), Witness.Told.Secret.runs @free,
    Witness.Whole.AtSign.blamed fun h => ⟨free h, (withReasons h).2.2.1⟩⟩
end Rime.Tie
