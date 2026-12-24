import Glaze.Centred.Game.Statement.Grid
-- A copy of `Glaze.Finer.Game.Proof.GridStep` for lists of rows, files and three widths.
/-! # The price of the step to the grid -/
namespace Glaze.Game
open Real

theorem gridStep_mono (ρ : Row) {x y : ℝ} (h : x ≤ y) : gridStep ρ x ≤ gridStep ρ y := mul_le_mul_of_nonneg_left h (by positivity)
theorem le_two_rpow {a t : ℝ} (ht : 0 ≤ t) (h : a ≤ 0.69 * t + 1) : a ≤ 2 ^ t := by
  rw [rpow_def_of_pos two_pos]
  exact h.trans (le_trans (by nlinarith [log_two_gt_d9]) (add_one_le_exp _))
theorem gridStep_cost : GridCost := fun _ _ hx =>
  mul_le_mul (le_two_rpow (by norm_num) (by norm_num)) (le_max_right ..) hx (by positivity)

end Glaze.Game
