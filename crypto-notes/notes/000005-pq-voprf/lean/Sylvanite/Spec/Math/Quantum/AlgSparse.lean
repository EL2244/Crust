import Sylvanite.Spec.Math.Quantum.AlgAdv
import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Spec.Lemmas.Math.Ring.Params
import Sylvanite.Spec.Select
import Sylvanite.Spec.Math.Oracle.Tape
import Sylvanite.Spec.Lemmas.Math.Sample.Small
import Sylvanite.Spec.PlayReductions
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
import Sylvanite.Spec.Nizk.Inst
import Sylvanite.Spec.Math.Quantum.Sparse
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Sparse
/-! `freeS`: a program run on the compressed oracle with a sorted list of at most `T` database entries. -/
open ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q Y K α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q} [LinearOrder K] (κ : M.D ↪ K) (T : ℕ)

/-- `free` on lists. -/
noncomputable def freeS (c : Prog R M (Q ⊕ Y) (SumR R RY) α) (L : Log Q R) (d : α) :
    Algo (Reg.withList R κ T ∅) Y RY α := (·.getD d) <$> (ops c L).runS κ T

end Quantum

end Sylvanite
