import MoulinMajority.Proof.Findings.Plan
open Moulin
noncomputable section
namespace MoulinMajority.Find
open Moulin.Proof

theorem two_rpow_low : (1.0866 : ℝ) / 2 ^ 23 ≤ 2 ^ (-22.88 : ℝ) := by
  have h10 : (1.0866 : ℝ) ^ (25 : ℕ) ≤ 2 ^ (3 : ℕ) := by norm_num
  have h1 : (1.0866 : ℝ) ≤ 2 ^ ((3 : ℝ) / 25) := by
    calc (1.0866 : ℝ) = ((1.0866 : ℝ) ^ (25 : ℕ)) ^ ((1 : ℝ) / 25) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ((2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 25) := Real.rpow_le_rpow (by positivity) h10 (by norm_num)
      _ = 2 ^ ((3 : ℝ) / 25) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h2 : (2 : ℝ) ^ (-22.88 : ℝ) = 2 ^ ((3 : ℝ) / 25) / 2 ^ 23 := by
    rw [show (-22.88 : ℝ) = (3 : ℝ) / 25 - (23 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]
  rw [h2]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem exp_low : Real.exp (-(2 * 8027 / 500)) ≤ 1 / 2.7 ^ 32 := by
  have e1 : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have e32 : (2.7 : ℝ) ^ 32 ≤ Real.exp 32 := by
    calc (2.7 : ℝ) ^ 32 ≤ Real.exp 1 ^ 32 := pow_le_pow_left₀ (by norm_num) e1 32
      _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num
  have mono : Real.exp (-(2 * 8027 / 500)) ≤ Real.exp (-32) := Real.exp_le_exp.2 (by norm_num)
  have m32 : Real.exp (-32) = (Real.exp 32)⁻¹ := Real.exp_neg 32
  calc Real.exp (-(2 * 8027 / 500)) ≤ (Real.exp 32)⁻¹ := m32 ▸ mono
    _ ≤ ((2.7 : ℝ) ^ 32)⁻¹ := inv_anti₀ (by positivity) e32
    _ = 1 / 2.7 ^ 32 := by rw [one_div]

theorem number : Number := by
  intro K k2 hK hk
  have hP : (0 : ℝ) < P := by norm_num
  have a : (K : ℝ) / P ≤ 2125260 / P := by
    apply div_le_div_of_nonneg_right _ hP.le
    exact_mod_cast hK
  have b : (k2 : ℝ) / (P : ℝ) ^ 8 ≤ 3881 / (P : ℝ) ^ 8 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hk
  have c : 1.00001 * 80 * Real.exp (-(2 * 8027 / 500)) ≤ 1.00001 * 80 * (1 / 2.7 ^ 32) := by
    have := exp_low; nlinarith [Real.exp_pos (-(2 * 8027 / 500))]
  refine le_trans ?_ two_rpow_low
  have d : (2125260 : ℝ) / P + 3881 / (P : ℝ) ^ 8 + 1.00001 * 80 * (1 / 2.7 ^ 32) ≤ 1.0866 / 2 ^ 23 := by
    simp only [P]; norm_num
  linarith
end MoulinMajority.Find
