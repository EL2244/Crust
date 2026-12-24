import Shared.Games.Base.MeanRime
noncomputable section
namespace Shared.Games.Lifted
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' Z α β σ τ φ : Type} {V : Z → Type}

export Common (fixed)
section
variable (g : (z : Z) → V z)
@[simp] theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = pure a := rfl
@[simp] theorem fixed_bind (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := by
  induction p with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
@[simp] theorem fixed_map (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := by
  rw [map_eq_pure_bind, fixed_bind]; rfl
@[simp] theorem fixed_sample (p : PMF α) : fixed g (sample p : Prog Z V α) = p := PMF.bind_pure p
@[simp] theorem fixed_call (z : Z) : fixed g (call z) = pure (g z) := rfl
theorem leaves_fixed {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
end
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask z k ih => exact fun v => ih v (hp v)
theorem leaves_true (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_any {P : β → Prop} (p : Prog Z V α) {f : α → Prog Z V β} (hf : ∀ a, Leaves P (f a)) :
    Leaves P (p >>= f) := leaves_bind (leaves_true p) fun a _ => hf a
theorem leaves_map {P : β → Prop} (p : Prog Z V α) {f : α → β} (hf : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_any p (f := fun a => pure (f a)) hf

end Shared.Games.Lifted
