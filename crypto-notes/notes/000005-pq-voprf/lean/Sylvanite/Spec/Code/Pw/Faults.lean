import Sylvanite.Spec.Code.Pw.Limit
import Sylvanite.Spec.Passwords.Faults
/-!
`okOr` and `doneOr` turn options and booleans into results that fail with a host error, and `failV` reads a result
with failures of the host.
-/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Faults

def okOr {α} : Option α → Res α | some a => .Ok a | none => .Err .Host
def doneOr (b : Bool) : Res Unit := if b then .Ok () else .Err .Host

/-- A result, with failures of the host. -/
def failV {ρ α} (v : ρ → α) : Res ρ → Except Fail α
  | .Ok a => .ok (v a)
  | .Err e => .error (errV e)

end Sylvanite.Impl.Pw
