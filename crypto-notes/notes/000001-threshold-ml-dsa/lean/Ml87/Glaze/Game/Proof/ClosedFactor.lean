import Ml87.Glaze.Game.Proof.Closed
/-! # The step to the grid, joined to the bounds in print -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine Real

theorem advantages_nonneg {Γ : Setting} (e : Γ.ρ.T ≠ Γ.ρ.N) (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) : 0 ≤ advantages U B := by
  rw [advantages, if_neg e]
  refine (keyOnly_nonneg (mappedDeal U) B).trans (((JointTest.ends _ B).1 _).trans_eq ?_)
  refine congrArg₂ (· + ·) (decides_shift ..) (congrArg (fun known => World.rom.stmsis87 (solving known B)) ?_)
  rw [mappedDeal, PMF.map_bind]; simp only [PMF.map_comp]; rfl
/-- A factor `2^a · 1.1` on `hardness` lies under the whole factor at `a + 0.14`. -/
theorem factor_le (cost : GridCost) {Γ : Setting} (n : Numbers) (U : PieceSet Γ.ρ) (B : Deal Γ.ρ → Public → P (Bytes × Sig)) (a : ℝ) :
    2 ^ a * 1.1 * max (2⁻¹ ^ 192) (hardness U B + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513) ≤
      n.onLattices Γ.ρ (a + 0.14) (advantages U B) := by
  have r : (1.1 : ℝ) ≤ 2 ^ (0.14 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 50) (by norm_num) (by positivity) ?_
    rw [← rpow_natCast (2 ^ (0.14 : ℝ)), ← rpow_mul zero_le_two, show (0.14 : ℝ) * (50 : ℕ) = (7 : ℕ) by norm_num, rpow_natCast]; norm_num
  have one : (1 : ℝ) ≤ 2 ^ (0.04 : ℝ) := one_le_rpow one_le_two (by norm_num)
  rw [Numbers.onLattices, add_assoc (hardness U B), add_assoc (max _ _)]
  have y : (0 : ℝ) ≤ n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513 := by positivity
  generalize (n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) = y' at y
  have lo := le_max_left (2⁻¹ ^ 192 : ℝ) (advantages U B)
  have p : (0 : ℝ) ≤ 2⁻¹ ^ 192 := by positivity
  have f : (2 : ℝ) ^ a * 1.1 ≤ 2 ^ (a + 0.14) := by rw [rpow_add two_pos]; gcongr
  split_ifs with e
  · have same : advantages U B = hardness U B := if_pos e
    refine mul_le_mul f (max_le (by linarith) ?_) (le_max_of_le_left p) (by positivity)
    rw [same]; exact add_le_add_left (le_max_right ..) _
  · have step : hardness U B = gridStep Γ.ρ (advantages U B) := by rw [hardness, advantages, if_neg e, if_neg e]
    have c := cost Γ.ρ _ (advantages_nonneg e U B)
    rw [rpow_add two_pos (a + 0.14), mul_assoc (2 ^ (a + 0.14)), step]
    refine mul_le_mul f (max_le ?_ ?_) (le_max_of_le_left p) (by positivity) <;> nlinarith

theorem factorOverCoins_of (h : Closed) (cost : GridCost) : FactorOverCoins := by
  intro ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt
  refine (h ρ row L Qa Qs q qM a s cap C Qr U j A sub cnt).1.trans (add_le_add_right ?_ _)
  have := factor_le cost (.proved Qa Qs q qM) U (solver C (.proved Qa Qs q qM) Qr U j A) 0.41
  rwa [show (0.41 + 0.14 : ℝ) = 0.55 by norm_num, div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast, ← inv_pow] at this
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness advantages in
theorem factorPrinted_of (h : ClosedPrinted) (cost : GridCost) : FactorPrinted := by
  intro ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA
  refine (h ρ row L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).1.trans
    (OnWire.total_mono (add_le_add_right (add_le_add_right ?_ _) _))
  exact (factor_le cost (.proved Qa Qs q qM) U _ 0.53).trans_eq (by rw [show (0.53 + 0.14 : ℝ) = 0.67 by norm_num])

end Glaze.Game
