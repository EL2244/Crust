import Sylvanite.Spec.Code.Pw.Defs
import Sylvanite.Spec.Lemmas.Eqns.Spec.Fips202.Lanes
import Sylvanite.Spec.Lemmas.Eqns.Impl.HashView
/-! Equations for `bytesV`, `resV`, the two branches of `?` and the length of `be32`. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
variable {α : Type}

@[simp] theorem bytesV_cons (a : U8) (b : List U8) : bytesV (a :: b) = a.bv :: bytesV b := rfl
@[simp] theorem bytesV_nil : bytesV [] = [] := rfl
/-- The two branches of `?`. -/
@[simp] theorem branch_ok {T E} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (E := E) (.Ok v) = .ok (.Continue v) := rfl
@[simp] theorem branch_err {T E} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (T := T) (.Err e) = .ok (.Break (.Err e)) := rfl
@[simp] theorem resV_ok {ρ} (v : ρ → α) (a : ρ) : resV v (.Ok a) = some (.ok (v a)) := rfl
@[simp] theorem resV_err {ρ} (v : ρ → α) (e) : resV v (.Err e) = (errV e).map .error := rfl
@[simp] theorem length_be32 (n : ℕ) : (be32 n).length = 4 := rfl
end Sylvanite.Impl.Pw
