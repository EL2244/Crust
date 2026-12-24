import Sylvanite.Spec.Cost.Claims
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Spec.Traced.Bound.Logic
/-! The cost of copying declassified words: `copied` counts one step for each word that a trace declassifies. -/
open Aeneas Aeneas.Std sylvanite_reduce
namespace Sylvanite.Cost
open Final Model Scheme Impl
open Leak (Shown pubs)

/-- The steps of a trace when every declassified word is copied. -/
def copied (t : Leak.Trace) : ℕ := (t.map Leak.Bound.words).sum

end Sylvanite.Cost
