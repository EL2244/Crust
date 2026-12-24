import Sylvanite.Spec.Lemmas.Traced.LogicMore
/-! The count `words` of an event: one, or the number of words it declassifies, for bounds on a run that returns. -/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak.Bound
open core.slice.index
set_option linter.dupNamespace false

/-- One, or the number of words that are declassified. -/
def words : Ev → ℕ | .pub v => max 1 v.length | _ => 1

end Sylvanite.Leak.Bound
