import Sylvanite.Spec.Traced.DeclRules
/-!
Forms in which Spec/Traced/Says states the values that a call declassifies. Under `given` and `each` the code computes a value or a
state: it is public, enters one comparison, or is fixed by a theorem on results (the claims, tools/coverage).
-/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak
variable {α β ε : Type}

/-- `w a` if `m` returns `a`. -/
def given (m : Result α) (w : α → Pubs) : Pubs :=
  match m.match with
  | .ok a => w a
  | _ => []
/-- `w a` if `r` is `Ok a`, `v e` if it is `Err e`. -/
def either (r : core.result.Result α ε) (w : α → Pubs) (v : ε → Pubs) : Pubs :=
  match r with
  | .Ok a => w a
  | .Err e => v e
def whenOk (r : core.result.Result α ε) (w : α → Pubs) : Pubs := either r w fun _ => []
/-- `w a` if `m` returns `Ok a`. -/
def givenOk (m : Result (core.result.Result α ε)) (w : α → Pubs) : Pubs := given m (whenOk · w)
/-- The same for a call that also returns a state. -/
def givenOk₂ (m : Result (core.result.Result α ε × β)) (w : α → β → Pubs) : Pubs :=
  given m fun p => whenOk p.1 (w · p.2)
/-- `w a` if `m` returns `some a`. -/
def givenSome (m : Result (Option α)) (w : α → Pubs) : Pubs := given m (·.elim [] w)
/-- `w x` for the states `x` that the translated loop visits, in order. -/
def each (body : α → Result (ControlFlow α β)) (w : α → Pubs) (x : α) : Pubs :=
  pubs (Tr.loop body (fun s => (w s).map .pub) x)

/-- A string as a whole. -/
def whole (s : List U8) : Pubs := [s.map (·.val)]
/-- One comparison: nothing if the lengths differ, else one bit, whether the strings differ. -/
def differ (a b : List U8) : Pubs := if a.length = b.length then [[if a = b then 0 else 1]] else []

end Sylvanite.Leak
