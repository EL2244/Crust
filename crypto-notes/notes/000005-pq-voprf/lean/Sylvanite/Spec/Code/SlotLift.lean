import Sylvanite.Spec.Lemmas.Code.FpVal
import Sylvanite.Spec.Math.Slot
/-!
`gi`, the entries of a list as integers, and `zpoly`, the element of Z[Y]/(Y^d + 1) whose coefficients are the first d
entries.
-/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
open _root_.Sylvanite.Neg

/-- Entry i as an integer (zero past the end). -/
def gi (l : List I64) (i : ℕ) : ℤ := l[i]!.val
/-- The element of Z[Y]/(Y^d + 1) whose coefficients are the first d entries. -/
noncomputable def zpoly (d : ℕ) (l : List I64) : Neg ℤ d := ofSeq d (gi l)

end Sylvanite.Impl
