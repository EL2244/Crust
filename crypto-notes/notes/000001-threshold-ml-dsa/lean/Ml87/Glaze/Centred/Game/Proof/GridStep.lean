import Ml87.Glaze.Centred.Game.Statement.Grid
-- A copy of `Glaze.Centred.Game.Proof.GridStep` at the constants of ML-DSA-87.
/-! # The price of the step to the grid: it is monotone, and it costs at most 0.02 bit -/
namespace Glaze.Game
open Real

theorem gridStep_mono (ρ : Row) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : gridStep ρ x ≤ gridStep ρ y :=
  rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
theorem divergence_le : (2 : ℝ) ^ (-7.5 : ℝ) ≤ 0.005525 := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) (by
  rw [← rpow_natCast (2 ^ (-7.5 : ℝ)), ← rpow_mul zero_le_two, show (-7.5 * (2 : ℕ) : ℝ) = -(15 : ℕ) by norm_num, rpow_neg zero_le_two, rpow_natCast]
  norm_num)
theorem gridStep_cost : GridCost := fun ρ x hx => by
  refine (gridStep_mono ρ hx (le_max_right (2⁻¹ ^ 192) x)).trans ?_
  have lo := le_max_left (2⁻¹ ^ 192 : ℝ) x
  generalize max (2⁻¹ ^ 192 : ℝ) x = m at lo
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) lo
  have l := log_le_log (by positivity) lo
  have d := divergence_le
  rw [log_pow, log_inv] at l
  rw [gridStep, rpow_def_of_pos (by positivity), rpow_def_of_pos two_pos 0.02, log_mul (exp_pos _).ne' m0.ne', log_exp, ← exp_log m0, ← exp_add,
    log_exp]
  refine exp_le_exp.2 ?_
  push_cast at l
  nlinarith [log_two_gt_d9]

end Glaze.Game
