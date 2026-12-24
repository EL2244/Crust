import Moulin.Proof.Engine.RedrawMateCalc
import MoulinUnaided.Carries.Statement.Party
open Common.Coin Shared.Circuit
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α β γ : Type}

variable {Δ : Points G} {δ : Dealt} {N : Option β → Prop} {W : Option β → Option β → Prop}
theorem tw_productsC (D : Scene G) (j : Party G) (y pr) {f f' : Got G × Scene G → Steps G β}
    (h : ∀ r g, Tw Δ δ N W (f (r, took D 3 r)) (f' ({ r with given := g }, took D 3 r))) :
    Tw Δ δ N W (D.productsC j y pr >>= f) (D.productsC j y pr >>= f') := by
  simp only [Scene.productsC, bind_assoc, pure_bind]
  refine tw_same (quiet_run_guard _) fun _ => tw_fly _ _ _ (alike_self fun h1 => ?_) fun r g _ =>
    tw_same (quiet_run_guard _) fun _ => h r g
  dsimp only at h1; split at h1 <;> cases h1
end Moulin.Engine.Redraw
