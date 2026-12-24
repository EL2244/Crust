import Common.LowBits.Proof.Plan
/-! # The count of probes -/
noncomputable section
namespace Common.LowBits
open Real

theorem cone_le {N : ℕ} (lo : 274877906944 ≤ N) (hi : N ≤ 274877906944) : cone N ≤ 1 / 2 ^ 256 := by
  unfold cone
  have l2 : log 2 < 0.6931471808 := log_two_lt_d9
  have two (n : ℕ) : (2 : ℝ) ^ n = exp (n * log 2) := by rw [exp_nat_mul, exp_log two_pos]
  have hm : (274877906689 : ℝ) ≤ (N - 255 : ℕ) := by exact_mod_cast (show 274877906689 ≤ N - 255 by omega)
  have hN : (N : ℝ) ≤ 274877906944 := by exact_mod_cast hi
  generalize N - 255 = m at hm
  have h1 : (1 - 1 / 25000000 : ℝ) ^ m ≤ exp (-10995) := by
    refine (pow_le_pow_left₀ (by norm_num) (one_sub_le_exp_neg (1 / 25000000)) _).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    linarith
  have h2 : (256 * (N : ℝ) + 1) ^ 255 ≤ exp (255 * (47 * log 2)) := by
    have : (256 * (N : ℝ) + 1) ≤ exp ((47 : ℕ) * log 2) := by
      rw [← two]
      linarith
    refine (pow_le_pow_left₀ (by positivity) this _).trans ?_
    rw [← exp_nat_mul]
    norm_num
  have h3 : (12 : ℝ) ≤ exp ((4 : ℕ) * log 2) := by
    rw [← two]
    norm_num
  refine (mul_le_mul (mul_le_mul h3 h2 (by positivity) (exp_pos _).le) h1 (by positivity) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, two, one_div, ← exp_neg, exp_le_exp]
  push_cast
  linarith

theorem count : Count := cone_le (by norm_num) (by norm_num)
end Common.LowBits
