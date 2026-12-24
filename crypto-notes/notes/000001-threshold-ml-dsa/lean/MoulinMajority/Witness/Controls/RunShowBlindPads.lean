import MoulinMajority.Witness.Controls.RunShowBlindLost
import MoulinMajority.Witness.Controls.RunShowWalkPads
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem pad_shift_le (j : Party G3) (y : Fp) (Q : Fp → ℝ≥0∞) (hQ : ∑ g, Q g ≤ 1) :
    avg (unif (Table G3)) (fun π => Q (y + (padOver j univ (fun i => (π j i, π i j)) .online 0).1)) ≤
      (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
  have e (x : Fp) : Q x = ∑ g, Q g * (if x = g then (1 : ℝ≥0∞) else 0) := by
    simp
  have e2 (g : Fp) : avg (unif (Table G3))
      (fun π => Q g * (if y + (padOver j univ (fun i => (π j i, π i j)) .online 0).1 = g then (1 : ℝ≥0∞) else 0)) =
      Q g * (Fintype.card Fp : ℝ≥0∞)⁻¹ := by
    rw [← walk_pad_hit j y g]
    unfold avg
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun π => ?_
    exact mul_left_comm _ _ _
  calc avg (unif (Table G3)) (fun π => Q (y + (padOver j univ (fun i => (π j i, π i j)) .online 0).1))
      = avg (unif (Table G3)) (fun π => ∑ g, Q g *
          (if y + (padOver j univ (fun i => (π j i, π i j)) .online 0).1 = g then (1 : ℝ≥0∞) else 0)) := by
        exact congrArg _ (funext fun π => e _)
    _ = ∑ g, Q g * (Fintype.card Fp : ℝ≥0∞)⁻¹ := by rw [avg_fsum']; exact Finset.sum_congr rfl fun g _ => e2 g
    _ = (∑ g, Q g) * (Fintype.card Fp : ℝ≥0∞)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (Fintype.card Fp : ℝ≥0∞)⁻¹ := by gcongr
    _ = _ := one_mul _
end MoulinMajority.Ablation.Game
