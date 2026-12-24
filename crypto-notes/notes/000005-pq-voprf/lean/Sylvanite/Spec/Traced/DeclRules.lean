import Sylvanite.Spec.Lemmas.Traced.LogicMore
import Sylvanite.Spec.Leak.Depth
import Sylvanite.Spec.Lemmas.Eqns.Spec.Leak.Trace
import Sylvanite.Spec.Lemmas.Eqns.Spec.Leak.Depth
/-!
`Good q n t`: calls in `t` are balanced and nest at most `n` deep, and if `q` then `t` declassifies nothing. With
`pubs_append`, `Ev.plain` and `Pubs`, for the passes over one run.
-/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak

def Good (q : Bool) (n : ℕ) (t : Trace) : Prop :=
  (∀ c s m, c + n ≤ m → depthFrom c s ≤ m → depthFrom c (t ++ s) ≤ m) ∧ (q = true → pubs t = [])

@[simp] theorem pubs_append (t s : Trace) : pubs (t ++ s) = pubs t ++ pubs s := List.filterMap_append

def Ev.plain : Ev → Bool
  | .call | .ret | .pub _ => false
  | _ => true

abbrev Pubs := List (List ℕ)

end Sylvanite.Leak
