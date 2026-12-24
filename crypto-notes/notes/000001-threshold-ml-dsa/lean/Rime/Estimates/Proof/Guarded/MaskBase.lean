import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Rest
noncomputable section
namespace Rime.Estimates.Strict.Masked
open Classical Function Shared.Games Common Rime.Estimates.Masked
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (g : Group (setting ρ W))
def late : Req ρ W → Prop | .reveal .. | .sign .. | .answer .. => True | _ => False

end Rime.Estimates.Strict.Masked
