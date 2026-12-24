import Sylvanite.Spec.Math.Quantum.PrfReal
import Sylvanite.Spec.Math.Quantum.PrfVal
import Sylvanite.Spec.Lemmas.Math.Quantum.LocalMore
import Sylvanite.Spec.Lemmas.Math.Ring.Params
/-! The state of servers that answer from witnesses and symbols, and a call of a protocol hash. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Suite.QPrf
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {u : ℕ} {QR : Type} {RR : QR → Type}
/-- The responses so far, and a point at which direct evaluation failed. -/
abbrev WSt (S : Suite) (u : ℕ) := List ((Grp S u × S.P.Ct) × S.Response) × Option (Tri S u)

def askH (q : S.HQ) : Comp (Q S QR) (R S RR) (S.HR q) := ask (R := R S RR) (.inl q)

end Sylvanite.Suite.QPrf
