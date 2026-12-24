import LateApproval.Proof.Games
import LateApproval.Proof.Plan
import MoulinTables.Proof.Three

/-! # Three rounds: the signer with rules, what it excuses, and its simulator -/
noncomputable section
namespace LateApproval.Three
open Common Common.KeyOnly Finset Function Classical MoulinTables
variable {p : Profile}

/-- A list on the message has passed. -/
def excused (s : Option (Seen₃ p × Vault p)) (msg : Bytes) (_ : High) : Prop := ∃ t ∈ s, Passed t.1 msg
/-- A caller of the vault, as a caller of the late games. -/
def lifted {α : Type} (D : Prog (Ask p) Ask.Shown α) : Prog (Use₃ p) Use.Shown α := D.via fun x => .ask x.use fun r => .ret (x.down r.1, r.2)
variable (p) in
/-- The simulator of the statement, beside the signer with rules. -/
abbrev sparer (N : Counts) : Sparing (ruled p N) := { Sim := Sim p, Side := Side, start := {}, step := simulate, fix := fun s o => pure (writes s o) }

end LateApproval.Three
