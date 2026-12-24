import Sylvanite.Spec.Code.Pw.Defs
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
import Sylvanite.Spec.Lemmas.Eqns.Spec.Fips202.Lanes
/-! Running parties against a host. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw
variable {η K St SK α β : Type}

@[simp] theorem except_map_ok {ε} (f : α → β) (x : α) : Except.map f (.ok x : Except ε α) = .ok (f x) := rfl
@[simp] theorem except_map_error {ε} (f : α → β) (e : ε) : Except.map f (.error e) = .error e := rfl

section
variable (a : ∀ q : Call K St SK, η → q.Ans × η)
@[simp] theorem exec_pure (x : α) (h : η) : exec a (pure x : Hon K St SK α) h = some (x, h) := rfl
@[simp] theorem exec_cpure (x : α) (h : η) : exec a (.pure x : Hon K St SK α) h = some (x, h) := rfl
@[simp] theorem exec_run_pure (x : α) (h : η) : exec a (pure x : Party K St SK α).run h = some (.ok x, h) := rfl
@[simp] theorem exec_run_throw (e : Err) (h : η) :
    exec a (throw e : Party K St SK α).run h = some (.error e, h) := rfl
@[simp] theorem exec_call (q : Call K St SK) (h : η) :
    exec a (call q).run h = some (.ok (a q h).1, (a q h).2) := rfl
@[simp] theorem exec_lift (e : Except Err α) (h : η) : exec a (lift e : Party K St SK α).run h = some (e, h) := rfl
@[simp] theorem exec_rand (n : ℕ) (h : η) :
    exec a (Pw.rand n).run h = some (.ok (a (.rand n) h).1, (a (.rand n) h).2) := rfl

@[simp] theorem exec_hard (c s y) (h : η) : exec a (ExceptT.run (α := Bytes) (call (.hard c s y))) h =
    some (.ok (a (.hard c s y) h).1, (a (.hard c s y) h).2) := rfl
@[simp] theorem exec_blind (k t x) (h : η) : exec a (ExceptT.run (α := Option (Bytes × St)) (call (.oprf (.blind k t x)))) h =
    some (.ok (a (.oprf (.blind k t x)) h).1, (a (.oprf (.blind k t x)) h).2) := rfl
@[simp] theorem exec_finalize (s r) (h : η) : exec a (ExceptT.run (α := Option Bytes) (call (.oprf (.finalize s r)))) h =
    some (.ok (a (.oprf (.finalize s r)) h).1, (a (.oprf (.finalize s r)) h).2) := rfl
@[simp] theorem exec_evaluate (k t r) (h : η) : exec a (ExceptT.run (α := Option Bytes) (call (.oprf (.evaluate k t r)))) h =
    some (.ok (a (.oprf (.evaluate k t r)) h).1, (a (.oprf (.evaluate k t r)) h).2) := rfl

end

variable {𝒪 : List Byte → Block} [Hashing 𝒪]
/-- The values of `hash` and `mask` under the code's hash function. -/
def hashV (n : ℕ) (label : String) (fields : List Bytes) : Bytes :=
  first n (hashFn (domain ++ frame label fields))
end Sylvanite.Impl.Pw
