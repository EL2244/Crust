import Sylvanite.Spec.Code.Pw.Session
/-! `asksV`: the key references and requests of a list of asks, as byte strings. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
def asksV (l : List gate.Ask) : List (Bytes × Bytes) := l.map fun a => (bV a.kref, bV a.request)

end Sylvanite.Impl.Pw
