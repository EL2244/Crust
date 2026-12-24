import Sylvanite.Spec.Final.QClaimsAim
import Sylvanite.Proof.Math.Leak.QExtraWork
/-! The condition `Aimless`: completing the leakage makes no `Aimed` query, that is, no query on strings of H2 or CHECK. -/
namespace Sylvanite.Final
open Model Quantum Bridge Tell
variable {Leak Leak' α : Type} {M : Reg Bytes} (E : View → Comp Bytes (RB Bytes Block) (Leak → Leak'))

def Aimless : Prop := ∀ v, (E v).Cost (fun b => if Aimed b then 1 else 0) 0

end Sylvanite.Final
