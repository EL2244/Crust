import Moulin.Proof.Engine.RedrawVeilStep
import MoulinUnaided.Carries.Proof.Engine.RedrawRear
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {σ α β K : Type} (h : Network G σ) (g : Option α × σ → ℝ≥0∞)

attribute [local irreducible] Quiet

variable (D : Scene G) (j : Party G) (a : Lists G)
variable {h} (g : Option (Kept G) × σ → ℝ≥0∞) (s : σ) (l : Inputs)
def afterC (S : (Fin 176 → O) → (Slot G → O) → Spot → Fq) (a : Lists G) (u : Field G → O) : ℝ≥0∞ :=
  pays h g (rearC D j a (a.msg D j (samples3 j u)) (a.rem D (samples3 j u)) (S (a.rem D (samples3 j u))) l) s
theorem after_bareC (S : (Fin 176 → O) → (Slot G → O) → Spot → Fq) :
    mean (lawD (G := G) true flat) (afterC (h := h) D j g s l S a) =
      mean (lawD (G := G) true flat) (afterC (h := h) D j g s l S a.bare) := by
  rw [← mean_star a.n.known (afterC (h := h) D j g s l S a.bare)]
  refine Hop.mean_ext _ fun u => ?_
  unfold afterC
  rw [rem_star, msg_star]
  rfl
theorem rear_shiftC (m : Field G → O) (res : Fin 176 → O) :
    mean (unif (Spot → Fq)) (fun z => pays h g (rearC D j a m res (fun _ => z) l) s) =
      mean (unif (Spot → Fq)) fun z =>
        pays h g (rearC D j a m res (fun R v => z v - cell (R (.ph v.1)) v.2) l) s := by
  refine pays_mix h g _ _ (fun ⟨r, D'⟩ s => ?_) s
  dsimp only
  cases r.rest with
  | none => rfl
  | some keys =>
    refine pays_mix h g _ _ (fun _ s => ?_) s
    refine Eq.trans ?_ (mean_flat_add (fun v : Spot => cell (D'.rest D'.V m keys (.ph v.1)) v.2) _)
    simp only [Pi.add_apply, add_sub_cancel_right]
end Moulin.Engine.Redraw
