import Common.Prog
open Common

noncomputable section
namespace Graupel.Proof.Games
open Classical Finset Function
open scoped ENNReal

variable {α β γ : Type}

instance {Q : Type} {R : Q → Type} : LawfulMonad (Prog Q R) := by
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

end Graupel.Proof.Games
