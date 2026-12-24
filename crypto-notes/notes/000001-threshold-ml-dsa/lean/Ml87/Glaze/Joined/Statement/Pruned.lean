import Common.Laws
-- The first definition of `Common.Ladder.Statement.Pruned`, which reads no constant of the format.
/-! # Programs with no path of chance zero -/
noncomputable section
namespace Common
open Classical

/-- The program with each draw sent back to its support: a value outside it is read as one fixed value inside. -/
def prune {Q α : Type} {R : Q → Type} : Prog Q R α → Prog Q R α
  | .ret a => .ret a
  | .draw p k => .draw p fun b => prune (k (if b ∈ p.support then b else p.support_nonempty.some))
  | .ask x k => .ask x fun r => prune (k r)

end Common
