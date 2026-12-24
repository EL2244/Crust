import HelpedWhiteout.Statement.Game
/-! # The adversary's outputs exist -/
namespace HelpedWhiteout.Witness
open Common

/-- For each bound `w` and message, some output lists `w` signatures on the message. -/
theorem output_built (w : ℕ) (msg : Bytes) : ∃ f : Output w, f.msg = msg ∧ f.n = w :=
  ⟨⟨msg, w, le_rfl, fun _ => ⟨[], 0, fun _ => false⟩⟩, rfl, rfl⟩

end HelpedWhiteout.Witness
