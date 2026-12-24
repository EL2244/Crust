import Common.Hops.Main
import Common.Tools.Prog
/-! # Code on fixed tables: rules that simp uses -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop
variable {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z)

@[simp] theorem fix_call (z : Z) : fixed g (call z : Prog Z V (V z)) = PMF.pure (g z) := rfl
@[simp] theorem fix_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
@[simp] theorem fix_pure (a : α) : fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fix_bind (p : Prog Z V α) (f : α → Prog Z V β) : fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) :=
  fixed_bind g p f
@[simp] theorem fix_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_map g f p
@[simp] theorem fix_each {n : ℕ} (f : Fin n → Prog Z V α) : fixed g (each n f) = each n fun i => fixed g (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [each, fix_bind, ih, fix_pure]; rfl
@[simp] theorem each_pure_pmf {n : ℕ} (a : Fin n → α) : (each n fun i => PMF.pure (a i)) = PMF.pure a := by
  induction n with
  | zero => show PMF.pure Fin.elim0 = _; congr 1; funext i; exact i.elim0
  | succ n ih =>
    show ((PMF.pure (a 0)).bind fun x => (each n fun i => PMF.pure (a i.succ)).bind fun w => PMF.pure (Fin.cons (α := fun _ => α) x w)) = _
    rw [PMF.pure_bind, ih (fun i => a i.succ), PMF.pure_bind]
    exact congrArg _ (Fin.cons_self_tail a)
@[simp] theorem fix_ite (c : Prop) [Decidable c] (p q : Prog Z V α) : fixed g (if c then p else q) = if c then fixed g p else fixed g q := by
  split_ifs <;> rfl
theorem fix_each_pure {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α} (h : ∀ i, fixed g (f i) = PMF.pure (a i)) :
    fixed g (each n f) = PMF.pure a := by rw [fix_each, funext h, each_pure_pmf]
theorem fix_then {p : Prog Z V α} {a : α} (h : fixed g p = PMF.pure a) (f : α → Prog Z V β) : fixed g (p >>= f) = fixed g (f a) := by
  rw [fix_bind, h, PMF.pure_bind]
/-- On tables that no draw reads, a route that draws nothing is a change of the table. -/
theorem fix_via {Z' : Type} {V' : Z' → Type} (r : (z : Z') → Prog Z V (V' z)) (gr : (z : Z') → V' z)
    (hr : ∀ z, fixed g (r z) = PMF.pure (gr z)) (p : Prog Z' V' α) : fixed g (p.via r) = fixed gr p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih =>
    show fixed g (r z >>= fun y => (k y).via r) = _
    rw [fix_bind, hr, PMF.pure_bind]; exact ih _
end AllLive.Proof
