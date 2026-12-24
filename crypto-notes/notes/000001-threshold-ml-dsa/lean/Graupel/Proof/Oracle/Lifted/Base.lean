import Common.Oracle
import Graupel.Proof.Games.Base.Mean
noncomputable section
namespace Graupel.Proof.Games.Lifted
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
end

end Graupel.Proof.Games.Lifted
