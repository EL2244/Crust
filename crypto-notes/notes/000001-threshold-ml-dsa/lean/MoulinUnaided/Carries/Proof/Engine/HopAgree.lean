import Moulin.Proof.Engine.HopAgree
import MoulinUnaided.Carries.Statement.Solvers
noncomputable section
namespace Moulin.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {y y' : Field G → O}

theorem covered_congrC (h : Agree y y') : Scene.coveredC y = Scene.coveredC y' := by
  funext D j x
  unfold Scene.coveredC
  simp only [first_congr h]
  iterate 5 refine bind_congr fun _ => ?_
  refine back_congr _ _ _ _ _ (fun l => ?_) _
  exact (Cong.refl _ _).sub ((Cong.refl _ _).mul (cong_b h _ l))
theorem formed_congrC (h : Agree y y') : Scene.formedC y = Scene.formedC y' := by
  funext D j x
  unfold Scene.formedC
  iterate 7 refine bind_congr fun _ => ?_
  extract_lets part noise slot x res σ i res' σ'
  refine bind_congr fun u => ?_
  extract_lets m m'
  have hm : m = m' := by
    refine first_congr (fun f => ?_) D x
    rcases f with ((⟨j, i⟩ | g | _ | g | r | c) | k | r | r | g | p | l | p) <;> dsimp only <;>
      first | exact h _ | exact Cong.refl _ _
  have hres : res = res' := funext fun i => congrArg (cen π0) (pos_add_congr (N := Q) _ (h (.ct i)))
  have hσ : σ = σ' := by simp only [σ, σ', hres]
  clear_value m m' σ σ' res res'
  rw [hm, hres, hσ]
theorem fair_coveredC (V : Code G → ℝ≥0∞) : Fair fun y => V (Scene.coveredC y) := fun _ _ h => congrArg V (covered_congrC h)
theorem fair_formedC (V : Code G → ℝ≥0∞) : Fair fun y => V (Scene.formedC y) := fun _ _ h => congrArg V (formed_congrC h)
end Moulin.Engine.Hop
