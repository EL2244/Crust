import MoulinMajority.Witness.Controls.GamePlan
open Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem small_lt : (Fintype.card Fp : ℝ≥0∞)⁻¹ + (G4.maxRuns : ℝ≥0∞) * ENNReal.ofReal (2 ^ (-329.2 : ℝ)) < 1 := by
  have hc : (2 : ℝ≥0∞) ≤ Fintype.card Fp := by
    rw [ZMod.card]; exact_mod_cast (by norm_num [Moulin.P] : 2 ≤ Moulin.P)
  have h1 : (Fintype.card Fp : ℝ≥0∞)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.2 hc
  have hr : (2 : ℝ) ^ (-329.2 : ℝ) ≤ 4⁻¹ := by
    calc (2 : ℝ) ^ (-329.2 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4⁻¹ := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have h2 : ENNReal.ofReal ((2 : ℝ) ^ (-329.2 : ℝ)) ≤ 4⁻¹ := by
    calc ENNReal.ofReal ((2 : ℝ) ^ (-329.2 : ℝ)) ≤ ENNReal.ofReal 4⁻¹ := ENNReal.ofReal_le_ofReal hr
      _ = 4⁻¹ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  have hn : (G4.maxRuns : ℝ≥0∞) = 1 := by simp [G4]
  rw [hn, one_mul]
  calc (Fintype.card Fp : ℝ≥0∞)⁻¹ + ENNReal.ofReal ((2 : ℝ) ^ (-329.2 : ℝ)) ≤ 2⁻¹ + 4⁻¹ := add_le_add h1 h2
    _ < 2⁻¹ + 2⁻¹ := ENNReal.add_lt_add_left (by simp) (ENNReal.inv_lt_inv.2 (by norm_num))
    _ = 1 := ENNReal.inv_two_add_inv_two
end MoulinMajority.Ablation.Game
