import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
import Sylvanite.Spec.Val
import Sylvanite.Spec.Code.Final.Code
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
import Sylvanite.Spec.Lemmas.Eqns.Impl.Final.Code
/-!
Helpers for reading the entry points: `bv`, the specification bytes of a slice, and the lemma `value_ok` about
`value`.
-/
open Aeneas Aeneas.Std

namespace Sylvanite.Impl.Code
open Final Bridge

abbrev bv (s : Str) : Bytes := bytesV s.val
theorem value_ok {α} (a : α) : value (.ok a) = some a := by simp [value]

end Sylvanite.Impl.Code
