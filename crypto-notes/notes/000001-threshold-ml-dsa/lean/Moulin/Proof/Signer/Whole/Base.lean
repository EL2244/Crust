import Moulin.Proof.Signer.Whole.FrameMean
import Moulin.Proof.Signer.Whole.Game
import Moulin.Proof.Signer.Whole.Plan
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

instance lawfulProg : LawfulMonad (Prog Q R) := by
  refine LawfulMonad.mk' (Prog Q R) ?_ ?_ ?_
  · intro α x
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
  · intro α β a f; rfl
  · intro α β γ x f g
    induction x with
    | ret a => rfl
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem serve_bind (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext fun b => ih b s)
  | ask x k ih => exact (bind_congr fun r => ih r.1 r.2).trans (bind_assoc (h x s) _ _).symm

section
variable (g : (z : Z) → V z)
@[simp] theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
@[simp] theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [map_eq_pure_bind, fixed_bind]; rfl
@[simp] theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
@[simp] theorem fixed_call (z : Z) : fixed g (call z) = PMF.pure (g z) := rfl
theorem fixed_each : ∀ (n : ℕ) (f : Fin n → Prog Z V α), fixed g (each n f) = each n fun i => fixed g (f i)
  | 0, _ => rfl
  | n + 1, f => by simp only [each, fixed_bind, fixed_each n, fixed_pure]; rfl
theorem each_pure : ∀ (n : ℕ) (a : Fin n → α), each n (fun i => PMF.pure (a i)) = PMF.pure a
  | 0, a => congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, a => by
    refine ext_mean fun F => ?_
    simp only [each, each_pure n, mean_bind', mean_pure, mean_pure']
    exact congrArg F (Fin.cons_self_tail a)
theorem fixed_each_pure {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α} (h : ∀ i, fixed g (f i) = PMF.pure (a i)) :
    fixed g (each n f) = PMF.pure a := by rw [fixed_each, funext h, each_pure]
end

variable (O : Table)
@[simp] theorem fixed_hash (y : Bytes) : fixed O (hash y) = PMF.pure (O (.h y)) := rfl
@[simp] theorem fixed_digest (pk : PK) (m : Bytes) : fixed O (digest hash pk m) = PMF.pure (O.mu pk m) := rfl
@[simp] theorem fixed_steer (row : Row) (A : Mat) (mu : Bytes) (wt : Digits) :
    fixed O (pickOffset row hash A mu wt) = PMF.pure (O.pick row A mu wt) := by
  unfold pickOffset
  rw [fixed_bind, fixed_each_pure O fun j => by rw [fixed_map, fixed_hash, PMF.pure_map], PMF.pure_bind, fixed_bind,
    fixed_each_pure O fun j => by rw [fixed_map, fixed_hash, PMF.pure_map], PMF.pure_bind]
  rfl

end Moulin.Proof.Up
