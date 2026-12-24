import Sylvanite.Spec.Code.Pw.Exec
import Sylvanite.Spec.Lemmas.Code.Pw.Strings
import Sylvanite.Spec.Passwords.Login
/-! `exec` on `pure`. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
variable {η K St SK : Type}
attribute [-simp] ExceptT.run_bind ExceptT.run_map ExceptT.run_pure ExceptT.run_throw ExceptT.run_lift

@[simp] theorem exec_epure {α} (a : ∀ q : Call K St SK, η → q.Ans × η) (x : α) (h : η) :
    exec a (ExceptT.pure x : Party K St SK α).run h = some (.ok x, h) := rfl
end Sylvanite.Impl.Pw
