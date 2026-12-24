import Sylvanite.Spec.Uc.QFree
import Sylvanite.Spec.Lemmas.Math.Uc.QLocal
import Sylvanite.Spec.Lemmas.Math.Quantum.LocalInst
import Sylvanite.Spec.Lemmas.Math.Quantum.PrfGateDefs
import Sylvanite.Spec.Math.Quantum.PrfVal
import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
import Sylvanite.Spec.Lemmas.Math.Final.ClientMain
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Math.Uc.QRel
/-! Private instances: each answer type `XR R O q` is finite and nonempty. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q O : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [Fintype O]
  [Nonempty O]
private instance : ∀ q, Fintype (XR R O q) := by rintro (q | q) <;> infer_instance
private instance : ∀ q, Nonempty (XR R O q) := by rintro (q | q) <;> infer_instance

end Sylvanite.Final.Uc
