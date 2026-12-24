-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.Cut`.
import Common.Hops.Proof.LawSim
import MoulinMajority.Adaptive.Static.Proof.Simulation.Steps
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Common.Hop (val_ret val_draw val_ask)
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type}

theorem val_split (h : (x : Q) → σ → PMF (R x × σ)) (f f₂ : α → σ → ℝ≥0∞) (f₁ : Unit → σ → ℝ≥0∞)
    (le : ∀ a s, f a s ≤ f₁ () s + f₂ a s) (p : Prog Q R α) (s : σ) :
    val h f p s ≤ val h f₁ ((fun _ => ()) <$> p) s + val h f₂ p s := by
  induction p generalizing s with
  | ret a => exact (val_ret ..).trans_le ((le a s).trans_eq (congrArg₂ _ (val_ret ..).symm (val_ret ..).symm))
  | draw q k ih =>
    exact (val_draw ..).trans_le ((Up.mean_mono _ fun b _ => ih b s).trans_eq ((Up.mean_add ..).trans
      (congrArg₂ _ (val_draw h f₁ q (fun b => (fun _ => ()) <$> k b) s).symm (val_draw ..).symm)))
  | ask x k ih =>
    exact (val_ask ..).trans_le ((Up.mean_mono _ fun r _ => ih r.1 r.2).trans_eq ((Up.mean_add ..).trans
      (congrArg₂ _ (val_ask h f₁ x (fun b => (fun _ => ()) <$> k b) s).symm (val_ask ..).symm)))

theorem cuts : Cuts := by
  intro G g A
  refine val_split (step Task.plan (leftMode g)) (fun a z => paid g (adversaryWins true) a z.2) (fun a z => lined g a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) (A ()) _
  simp only [paid, payOn, lined]
  by_cases h : z.2.2 = true
  · simp [h]
  · by_cases h' : z.2.1.Split
    · simp only [h, h', if_true, if_false, or_true, add_zero, Bool.false_eq_true]
      exact PMF.coe_le_one _ _
    · simp [h, h']
end MoulinMajority.Adaptive
