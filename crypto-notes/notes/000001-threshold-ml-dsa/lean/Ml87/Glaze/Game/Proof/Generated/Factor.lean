import Ml87.Glaze.Game.Statement.GeneratedRuns
/-! # The step to the grid, joined to the bound under a generated key -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real

/-- The price of the step holds at each real, since a power of a negative number at this exponent is not positive. -/
theorem step_any (cost : GridCost) (ρ : Row) (x : ℝ) : gridStep ρ x ≤ 2 ^ (0.04 : ℝ) * max (2⁻¹ ^ 192) x := by
  rcases le_or_gt 0 x with h | h
  · exact cost ρ x h
  · refine le_trans ?_ (mul_nonneg (by positivity) (le_max_of_le_left (by positivity)))
    have neg : Real.exp (2 ^ (if ρ.T = 5 then -6.1 else -7.5 : ℝ)) * x < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) h
    rw [gridStep, Real.rpow_def_of_neg neg]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_) <;> nlinarith [Real.pi_pos]
theorem priced_of (cost : GridCost) : Priced := by
  intro Γ n Qr U B hR hs
  rw [show lattices U B = gridStep Γ.ρ (plainSum U B) from rfl]
  generalize plainSum U B = x
  rw [Numbers.inPrint, priced, hR, hs, mul_one, show (0.45 : ℝ) = 0.41 + 0.04 by norm_num, rpow_add two_pos, mul_assoc, add_assoc (gridStep _ x),
    add_assoc (max _ x), div_eq_mul_inv n.Qa.cast (2 ^ 272), ← inv_pow]
  have y : (0 : ℝ) ≤ n.Qa * 2⁻¹ ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513 := by positivity
  generalize (n.Qa * 2⁻¹ ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) = y' at y
  have one : (1 : ℝ) ≤ 2 ^ (0.04 : ℝ) := one_le_rpow one_le_two (by norm_num)
  have lo := le_max_left (2⁻¹ ^ 192 : ℝ) x
  have p : (0 : ℝ) ≤ 2⁻¹ ^ 192 := by positivity
  have c := step_any cost Γ.ρ x
  gcongr
  refine max_le ?_ ?_ <;> nlinarith
attribute [local irreducible] lattices plainSum priced Numbers.inPrint generated solver' in
theorem factorKeys_of (step : Priced) (h : ClosedKeys) : FactorKeys := by
  intro ρ row lt L Qa Qs q qM Γ n a s t C Qr R _ R₀ U j A sub cnt
  refine (h ρ row lt L Qa Qs q qM a s t C Qr R R₀ U j A sub cnt).1.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  exact step Γ (guessed n) Qr U _ rfl rfl

end Glaze.Game.Generated
