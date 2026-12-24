import Consensus.Statement.Group
/-! # What the nodes of a group key let pass -/
noncomputable section
namespace Consensus.Witness.Gate
open Common Common.Threshold

variable {τ : Types} {O : Type} {RO : O → Type} (TS : Scheme τ O RO) (sg : Signing TS) (i : τ.Id) (run : ℕ)

/-- A command that is no request to sign, such as a move of the key, passes with no question to the chain. -/
theorem others (c : Command τ) (h : ∀ r, c ≠ .sign r) : test TS sg i run (some c) = pure true := by
  cases c with
  | sign r => exact absurd rfl (h r)
  | _ => rfl
/-- So does a request whose message names no header. -/
theorem nameless (r : Request τ) (h : sg.names r.msg = none) : test TS sg i run (some (.sign r)) = pure true := by
  simp only [test, h]

end Consensus.Witness.Gate
