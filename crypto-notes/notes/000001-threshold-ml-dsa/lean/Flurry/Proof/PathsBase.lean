import Flurry.Statement.Vectors
import ShortLived.Commit
import Flurry.Proof.Box
import Flurry.Proof.Base.BaseOra
import Flurry.Proof.Base.Turn
import Common.Oracle
import Common.Prog
/-! # Shared lemmas: leaves of programs -/
noncomputable section
open Common
namespace Flurry.Paths
open Classical Finset Function
open scoped ENNReal
variable {Q Q' Z α β σ τ φ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {w : ℕ}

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

end Flurry.Paths
