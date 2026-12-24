import Ml87.Glaze.Game.Statement.Grid
/-! # The price of the step to the grid: it is monotone, and it costs at most 0.04 bit -/
namespace Glaze.Game
open Real

theorem gridStep_nonneg (ρ : Row) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gridStep ρ x := rpow_nonneg (by positivity) _
theorem gridStep_mono (ρ : Row) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : gridStep ρ x ≤ gridStep ρ y :=
  rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
theorem gridStep_cost : GridCost := fun ρ x hx => by
  refine (gridStep_mono ρ hx (le_max_right (2⁻¹ ^ 192) x)).trans ?_
  have lo := le_max_left (2⁻¹ ^ 192 : ℝ) x
  generalize max (2⁻¹ ^ 192 : ℝ) x = m at lo
  have m0 : 0 < m := lt_of_lt_of_le (by positivity) lo
  have l := log_le_log (by positivity) lo
  have d : (2 : ℝ) ^ (if ρ.T = 5 then -6.1 else -7.5 : ℝ) ≤ 2 ^ (-6 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by split <;> norm_num)
  rw [rpow_neg zero_le_two, show (6 : ℝ) = (6 : ℕ) by norm_num, rpow_natCast] at d
  rw [log_pow, log_inv] at l
  rw [gridStep, rpow_def_of_pos (by positivity), rpow_def_of_pos two_pos 0.04, log_mul (exp_pos _).ne' m0.ne', log_exp, ← exp_log m0, ← exp_add,
    log_exp]
  refine exp_le_exp.2 ?_
  push_cast at l
  nlinarith [log_two_gt_d9]

end Glaze.Game
