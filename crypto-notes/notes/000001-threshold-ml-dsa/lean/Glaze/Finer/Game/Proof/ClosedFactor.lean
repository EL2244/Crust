import Glaze.Finer.Game.Proof.Closed
/-! # The step to the grid, joined to the bounds in print -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Real

theorem advantages_nonneg {Γ : Setting} (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) : 0 ≤ advantages U B := by
  refine (keyOnly_nonneg (mappedDeal U) B).trans (((JointTest.ends _ B).1 _).trans_eq ?_)
  refine congrArg₂ (· + ·) (decides_shift ..) (congrArg (fun known => World.rom.stmsis65 (solving known B)) ?_)
  rw [mappedDeal, PMF.map_bind]; simp only [PMF.map_comp]; rfl
/-- A factor `2^a · r` on `hardness` lies under the whole factor `2^b`. -/
theorem factor_le (cost : GridCost) {Γ : Setting} (n : Numbers) (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) {a b c r : ℝ}
    (hr : r ≤ 2 ^ c) (hb : a + c + 0.0001 ≤ b) :
    2 ^ a * r * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513) ≤ n.onLattices b (advantages U B) := by
  have one : (1 : ℝ) ≤ 2 ^ (0.0001 : ℝ) := one_le_rpow one_le_two (by norm_num)
  rw [Numbers.onLattices, add_assoc (hardness U B), add_assoc (max _ _)]
  have y : (0 : ℝ) ≤ n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513 := by positivity
  generalize (n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) = y' at y
  have lo := le_max_left (2⁻¹ ^ 192 : ℝ) (advantages U B)
  have p : (0 : ℝ) ≤ 2⁻¹ ^ 192 := by positivity
  have f : (2 : ℝ) ^ a * r ≤ 2 ^ (a + c) := by rw [rpow_add two_pos]; gcongr
  have g : (2 : ℝ) ^ (a + c) * 2 ^ (0.0001 : ℝ) ≤ 2 ^ b := by rw [← rpow_add two_pos]; exact rpow_le_rpow_of_exponent_le one_le_two hb
  have k := cost Γ.ρ _ (advantages_nonneg U B)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g (by linarith))
  rw [mul_assoc (2 ^ (a + c)), show hardness U B = gridStep Γ.ρ (advantages U B) from rfl]
  refine mul_le_mul f (max_le ?_ ?_) (le_max_of_le_left p) (by positivity) <;> nlinarith
theorem rate_bits : (1.18 : ℝ) ≤ 2 ^ (0.239 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) (by positivity) ?_
  rw [← rpow_natCast (2 ^ (0.239 : ℝ)), ← rpow_mul zero_le_two, show (0.239 : ℝ) * (1000 : ℕ) = (239 : ℕ) by norm_num, rpow_natCast]
  have := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : (1.18 : ℚ) ^ 1000 ≤ 2 ^ 239)
  rwa [Rat.cast_pow, Rat.cast_pow, Rat.cast_ofScientific, Rat.cast_ofNat] at this

theorem factorOverCoins_of (h : Closed) (cost : GridCost) : FactorOverCoins := by
  intro ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt
  refine (h ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt).1.trans (add_le_add_right ?_ _)
  have := factor_le cost (.proved Qa Qs q qM) U (solver C (.proved Qa Qs q qM) Qr U j A) (a := 0.43) (b := 0.67) rate_bits (by norm_num)
  rwa [div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast, ← inv_pow] at this
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness advantages in
theorem factorPrinted_of (h : ClosedPrinted) (cost : GridCost) : FactorPrinted := by
  intro ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA
  refine (h ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).1.trans
    (OnWire.total_mono (add_le_add_right (add_le_add_right ?_ _) _))
  exact factor_le cost (.proved Qa Qs q qM) U _ rate_bits (by norm_num)

end Glaze.Game
