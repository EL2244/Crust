import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Shared.Games.Base.MeanRime
noncomputable section
namespace Shared.Games.Lifted.OneH.Live
open Classical Finset Function
open Common
variable {Z α β : Type} {V : Z → Type}

def Path (g : (z : Z) → V z) : Prog Z V α → α → Prop
  | .ret a, b => a = b
  | .draw p k, b => ∃ x ∈ p.support, Path g (k x) b
  | .ask z k, b => Path g (k (g z)) b
variable {g : (z : Z) → V z}
theorem path_bind {p : Prog Z V α} {f : α → Prog Z V β} {a b} (h : Path g p a) (h' : Path g (f a) b) :
    Path g (p >>= f) b := by
  induction p with
  | ret c => cases h; exact h'
  | draw p k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask x k ih => exact ih _ h
theorem path_map {p : Prog Z V α} {f : α → β} {a} (h : Path g p a) : Path g (f <$> p) (f a) := by
  rw [map_eq_pure_bind]; exact path_bind h rfl

end Shared.Games.Lifted.OneH.Live
