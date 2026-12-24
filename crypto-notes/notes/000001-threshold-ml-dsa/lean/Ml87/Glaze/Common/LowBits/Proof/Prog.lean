import Ml87.Common.Dist
-- A copy of `Common.LowBits.Proof.Prog`, cut to what is used here, with no constant changed.
/-! # Laws of programs -/
noncomputable section
namespace Common.LowBits
open Classical Function
open scoped ENNReal
variable {Q Q' Q'' α β γ σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-! ## Programs form a lawful monad -/
theorem bind_ret (p : Prog Q R α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem bind_bind (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
instance lawfulProg : LawfulMonad (Prog Q R) :=
  LawfulMonad.mk' _ (id_map := bind_ret) (pure_bind := fun _ _ => rfl) (bind_assoc := bind_bind)

/-! ## Laws -/
theorem fixed_pure (g : (x : Q) → R x) (a : α) : fixed g (pure a : Prog Q R α) = .pure a := rfl
end Common.LowBits
