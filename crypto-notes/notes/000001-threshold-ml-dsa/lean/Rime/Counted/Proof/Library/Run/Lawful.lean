import Common.Laws
noncomputable section
namespace Rime.Counted.Library.Run
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' Z α β σ : Type} {R : Q → Type} {V : Z → Type}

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

section
variable (g : (z : Z) → V z)
@[simp] theorem fixed_pure (a : α) : fixed g (pure a : Prog Z V α) = PMF.pure a := rfl
@[simp] theorem fixed_call (z : Z) : fixed g (call z) = PMF.pure (g z) := rfl
end

end Rime.Counted.Library.Run
