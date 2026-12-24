import Common.Laws
import Ml87.Glaze.Common.Tools.Norm
import Ml87.Common.MLDSA
import Shared.Gauss.Lemmas.SampDefs
import Moulin.Model.Nonce
import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Glaze.Moulin.Statement.Sampler
import Common.Hops.Game
-- A copy of `MoulinUnaided.Proof.Box.Base`, cut to what is used here, with no constant changed.
open Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Common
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
end

end MoulinUnaided.Box
