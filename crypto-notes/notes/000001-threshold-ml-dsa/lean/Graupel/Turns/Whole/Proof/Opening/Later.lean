import Graupel.Turns.Whole.Proof.Split
import Graupel.Turns.Whole.Statement.Opening.Claim
/-! # Graupel with tokens: a forgery at the count of approvals is one at the opening -/
noncomputable section
namespace Graupel.Turns.Whole.Opening
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Proof.Text (lazy_of_fixed)
open Graupel.Proof.Hops.Tool
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party)

theorem forged_mono {P P' : Log (scheme F Z) → Forgery types → Prop} (h : ∀ w f, P w f → P' w f) (A) :
    chance F Z ((model F Z).forged 4 P) C A ≤ chance F Z ((model F Z).forged 4 P') C A := by
  rw [chance_reached, chance_reached]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_of_fixed _ fun g => ?_)
  simp only [fixed_bind, bind_true]
  refine avg_le_avg fun r _ => ?_
  rw [fixed_decide, fixed_decide]
  simp only [Model.forged, fixed_bind, Hyb.avg_bind', fixed_pure, avg_pure]
  refine avg_le_avg fun a _ => ?_
  by_cases u : a ∧ P r.2.1.log r.1
  · simp [indB, u.1, u.2, h _ _ u.2]
  · simp only [u, decide_false, indB]; simp
theorem later : Later := fun _ F Z C A => forged_mono F Z C (fun w f h => by
  rintro rid view D k line ⟨r, for', enough, all, exact'⟩
  refine h rid k line ⟨r, for', enough.trans (Finset.card_le_card fun c m => ?_), fun c m o => (all c m o).1, exact'⟩
  simp only [Finset.mem_filter] at m ⊢
  exact ⟨m.1, m.2.imp And.left id⟩) A
end Graupel.Turns.Whole.Opening
