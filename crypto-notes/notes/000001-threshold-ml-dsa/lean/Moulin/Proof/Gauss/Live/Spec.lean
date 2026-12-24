import Common.Prog
noncomputable section
namespace Shared.Gauss.Live
open Classical Finset Function Common
variable {I Q α : Type} {R : Q → Type}
abbrev Play {Q : Type} (R : Q → Type) := List ((x : Q) × R x)
def script : Play R → Prog Q R (Play R)
  | [] => .ret []
  | c :: l => .ask c.1 fun r => (⟨c.1, r⟩ :: ·) <$> script l

end Shared.Gauss.Live
