import Fips204.Statement.FromKeyOnly
/-! # The loss under the power 511/512 -/
noncomputable section
namespace MoulinMajority.ToStandard
open Common Finset Fips204 Real
set_option exponentiation.threshold 600

theorem power : (1.01 / 2 ^ 127 : ℝ) ^ (511 / 512 : ℝ) ≤ 0.9 / 2 ^ 126 := by
  refine le_of_pow_le_pow_left₀ (n := 512) (by norm_num) (by positivity) ?_
  rw [← rpow_natCast, ← rpow_mul (by positivity), show (511 / 512 * (512 : ℕ) : ℝ) = (511 : ℕ) by norm_num, rpow_natCast]
  norm_num
theorem one_key {y e : ℝ} (hy : 0 ≤ y) (he : 0 ≤ e) (h : e ≤ 1.01 / 2 ^ 127) :
    1.07 * (y + e) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133 ≤ 1.07 * y ^ (511 / 512 : ℝ) + 1 / 2 ^ 126 := by
  have a := rpow_add_le_add_rpow hy he (p := 511 / 512) (by norm_num) (by norm_num)
  have b := (rpow_le_rpow he h (z := 511 / 512) (by norm_num)).trans power
  have c : (1.07 * (0.9 / 2 ^ 126) + 1 / 2 ^ 133 : ℝ) ≤ 1 / 2 ^ 126 := by norm_num
  linarith
theorem keys {K : ℕ} {y : ℕ → ℝ} {l f : ℝ} (hy : ∀ κ, 0 ≤ y κ) (he : 0 ≤ l + f) (h : l + f ≤ 1.01 / 2 ^ 127) :
    ∑ κ ∈ range K, (1.07 * (y κ + l + f) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) ≤
      ∑ κ ∈ range K, 1.07 * y κ ^ (511 / 512 : ℝ) + K / 2 ^ 126 := by
  refine (sum_le_sum fun κ _ => (add_assoc (y κ) l f).symm ▸ one_key (hy κ) he h).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one_div]
theorem sizes (size : KeyOnlySize) (τ : Target) {n M : ℕ} (hn : n ≤ 2 ^ 128) (hM : M ≤ 2 ^ 90) :
    (0 ≤ τ.loss (n + 4522 * (M + 2)) + (n + 4096 * (M + 2)) / 2 ^ 512 ∧
      τ.loss (n + 4522 * (M + 2)) + (n + 4096 * (M + 2)) / 2 ^ 512 ≤ 1.01 / 2 ^ 127) ∧
    ((n + 1024 * (M + 2)) ^ 2 / 2 ^ 513 : ℝ) ≤ 1 / 2 ^ 256 := by
  obtain ⟨a, b⟩ := size τ (n + 4522 * (M + 2))
  have hn' : (n : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hn
  have hM' : (M : ℝ) ≤ 2 ^ 90 := by exact_mod_cast hM
  push_cast at b
  refine ⟨⟨add_nonneg a (by positivity), (add_le_add_left b _).trans ?_⟩, ?_⟩
  · calc _ ≤ 2.001 * (2 ^ 128 + 4522 * (2 ^ 90 + 2)) / 2 ^ 256 + 1 / 2 ^ 179 + (2 ^ 128 + 4096 * (2 ^ 90 + 2)) / 2 ^ 512 := by gcongr
      _ ≤ (_ : ℝ) := by norm_num
  · calc _ ≤ (2 ^ 128 + 1024 * (2 ^ 90 + 2)) ^ 2 / 2 ^ 513 := by gcongr
      _ ≤ (_ : ℝ) := by norm_num
end MoulinMajority.ToStandard
