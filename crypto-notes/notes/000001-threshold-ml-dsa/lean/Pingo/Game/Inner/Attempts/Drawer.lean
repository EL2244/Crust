import Pingo.Game.Inner.Attempts.Link
import Pingo.Game.Inner.Drawn

/-! # Pingo: the direction that nobody reads stays pending in the draw of a nonce -/
noncomputable section
namespace Pingo.Game.Attempts
open Classical Finset Function
open Common Coin Relation JointTest JointTest.Proof
open scoped ENNReal
variable {Γ : Family}

/-- Nonce and score have the joint distribution of the game on attempts. -/
theorem drawer_draws (G : Setting Γ) : G.T.Draws G.k G.drawer G.d := by
  intro A i hi w c
  refine ext_mean fun φ => ?_
  simp only [Setting.drawer, mean_bind, mean_map, mean_bind', mean_pure', mean_map']
  rw [G.facts.draws.apart]
  simp only [mean_bind', mean_pure']
  refine mean_congr _ fun u _ => Eq.trans (mean_congr _ fun y _ => ?_) (mean_lateCommit w u _ fun y s =>
    mean (Γ.draws.score (G.d.2 i A.1) c s.2) fun n => φ (JointTest.parts y, n.1))
  refine Eq.trans ?_ (mean_lateScore c y.2 fun n _ => φ (JointTest.parts y.1, n))
  simp only [mean_const]
end Pingo.Game.Attempts
