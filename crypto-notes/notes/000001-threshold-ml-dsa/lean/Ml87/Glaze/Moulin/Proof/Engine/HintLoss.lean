import Ml87.Glaze.Moulin.Engine.Rules
import Ml87.Glaze.Moulin.Proof.Engine.RulesSpec
import Ml87.Glaze.Moulin.Proof.Engine.HintLine
-- A copy of `Moulin.Proof.Engine.HintLoss`, cut to what is used here, with no constant changed.
open Common.Gauss
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal

theorem one_le_spreadOf {s : ℝ} (hs : 1 ≤ s) : 1 ≤ spreadOf s := by
  have := delta_nonneg s
  rw [spreadOf, one_le_div (sub_pos.mpr (delta_lt_one hs))]
  linarith
theorem spreadOf_eight : spreadOf 8 ^ 4 ≤ 1 + 2 ^ (-1000 : ℝ) := by
  have h1 := pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have hd : delta 8 ≤ 2 ^ (-(1006 : ℝ)) := by apply delta_le_rpow (by norm_num) <;> nlinarith
  have he : (2 : ℝ) ^ (-(1006 : ℝ)) = 2 ^ (-1000 : ℝ) / 64 := by
    rw [show (-(1006 : ℝ)) = -1000 - (6 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]
    norm_num
  have h1 : (2 : ℝ) ^ (-1000 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have h0 := delta_nonneg 8
  have hs := one_le_spreadOf (s := 8) (by norm_num)
  rw [he] at hd
  generalize (2 : ℝ) ^ (-1000 : ℝ) = e at *
  have hγ : spreadOf 8 ≤ 1 + 3 * delta 8 := by
    rw [spreadOf, div_le_iff₀ (by linarith)]
    nlinarith
  generalize delta 8 = x at *
  have hx : x ≤ 1 / 64 := by linarith
  have h2 : (1 + 3 * x) ^ 2 ≤ 1 + 7 * x := by nlinarith
  calc spreadOf 8 ^ 4 ≤ (1 + 3 * x) ^ 4 := by gcongr
    _ = ((1 + 3 * x) ^ 2) ^ 2 := by ring
    _ ≤ (1 + 7 * x) ^ 2 := by gcongr
    _ ≤ 1 + e := by nlinarith
theorem loss_le (n m : ℕ) {k : ℕ} (hk : k ≤ 4) {v : ℝ} (hv : 15 ≤ v) :
    (spreadOf 2.5 * spreadOf 8) ^ m * (spreadOf 8 ^ n) ^ k * perCoefficient v ^ n ≤ lossH n m v := by
  have hγ := one_le_spreadOf (s := 8) (by norm_num)
  have h25 := one_le_spreadOf (s := 2.5) (by norm_num)
  have h4 := spreadOf_eight
  have hC := one_le_perCoefficient hv
  have hl : lossH n m v = spreadOf 2.5 ^ m * (1 + 2 ^ (-1000 : ℝ)) ^ (n + m) * perCoefficient v ^ n := rfl
  rw [hl]
  generalize 1 + (2 : ℝ) ^ (-1000 : ℝ) = T at *
  generalize spreadOf 8 = γ at *
  have hγ4 : γ ≤ T := (le_self_pow₀ hγ (by norm_num)).trans h4
  have hn : (γ ^ n) ^ k ≤ T ^ n :=
    calc (γ ^ n) ^ k ≤ (γ ^ n) ^ 4 := pow_le_pow_right₀ (one_le_pow₀ hγ) hk
      _ = (γ ^ 4) ^ n := by ring
      _ ≤ T ^ n := by gcongr
  have hT : 0 ≤ T := by linarith
  calc _ = spreadOf 2.5 ^ m * ((γ ^ n) ^ k * γ ^ m) * perCoefficient v ^ n := by ring
    _ ≤ spreadOf 2.5 ^ m * (T ^ n * T ^ m) * perCoefficient v ^ n := by gcongr
    _ = _ := by rw [← pow_add]
end Moulin.Engine.Hint
