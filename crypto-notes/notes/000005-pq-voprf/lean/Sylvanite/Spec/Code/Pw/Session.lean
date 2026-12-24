import Sylvanite.Spec.Lemmas.Code.Pw.Strings
import Sylvanite.Spec.Code.Pw.Exec
import Sylvanite.Gen.Pw.Fail
/-!
Simp lemmas for `exec`, `fail.need`, `fail.check` and `is_ok`, and `Fresh`: at most eight unused sessions with short
responses.
-/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift
variable {η K St SK α : Type}
@[simp] theorem exec_epure_run (a : ∀ q : Call K St SK, η → q.Ans × η) (x : α) (h : η) :
    exec a (ExceptT.pure x : Party K St SK α).run h = some (.ok x, h) := rfl
@[simp] theorem need_none {T} (e) : fail.need (T := T) e none = .ok (.Err e) := rfl
@[simp] theorem need_some {T} (e) (x : T) : fail.need e (some x) = .ok (.Ok x) := rfl
@[simp] theorem check_true (e) : fail.check e true = .ok (.Ok ()) := rfl
@[simp] theorem check_false (e) : fail.check e false = .ok (.Err e) := rfl
@[simp] theorem is_ok_ok {T E} (x : T) : core.result.Result.is_ok (E := E) (.Ok x) = .ok true := rfl
@[simp] theorem is_ok_err {T E} (e : E) : core.result.Result.is_ok (T := T) (.Err e) = .ok false := rfl

/-- At most eight sessions, all unused, with short responses. -/
def Fresh (l : List (Option (session.Pending St))) : Prop :=
  l.length ≤ 8 ∧ ∀ o ∈ l, ∃ p, o = some p ∧ p.len.val < 2 ^ 20

end Sylvanite.Impl.Pw
