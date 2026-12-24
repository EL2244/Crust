import QuantumEngine.SecondBoundSplit
/-! The bounds at width 1600 and capacity 512. -/
open Finset
noncomputable section
namespace QueryEngine.IdealPermModel
set_option exponentiation.threshold 2000
theorem card_bits (b : ℕ) : Fintype.card (Bits b) = 2 ^ b := by simp [ZMod.card]
theorem nu_small {t : ℕ} (h : t ≤ 2 ^ 151) : 0 ≤ nu (Fintype.card (Bits 1600)) t ∧ nu (Fintype.card (Bits 1600)) t ≤ 1 / 2 ^ 500 := by
  have a : (t : ℝ) ≤ 2 ^ 151 := by exact_mod_cast h
  have c : √((t : ℝ) + 1) ≤ 2 ^ 76 := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  rw [nu, card_bits, show √((2 ^ 1600 : ℕ) : ℝ) = 2 ^ 800 from (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 (by norm_num)]
  refine ⟨by positivity, (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 3) (by norm_num))
    (by positivity)).trans (by norm_num)⟩
theorem a_small {t : ℕ} {n p x : ℝ} (h : t ≤ n) (p0 : 0 ≤ p) (x0 : 0 ≤ x) (e : 1.34 * (n + 1) ^ 3 * p ≤ x ^ 2) :
    √(1.34 * (t + 1) ^ 3 * p) ≤ x := Real.sqrt_le_iff.2 ⟨x0, le_trans (by gcongr) e⟩
theorem u_small {t₁ t₂ : ℕ} (K : ℕ) {q x y : ℝ} (h1 : t₁ ≤ 2 ^ 150) (h2 : t₂ ≤ 2 ^ 150) (hq : q ≤ K * (1 / 2 ^ 512)) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (hx : ((K + 2 ^ 150 + 1 + (2 ^ 150 + 1) : ℕ) : ℝ) ≤ x ^ 2) (hy : y ^ 2 ≤ ((K + 2 ^ 150 + 1 : ℕ) : ℝ)) :
    ∑ j ∈ range (t₂ + 1), √(q + (t₁ + j + 1 : ℕ) * (1 / 2 ^ 512)) ≤ 2 / 3 * (x ^ 3 - y ^ 3) * (1 / 2 ^ 256) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((root_tail (K + 2 ^ 150 + 1) (2 ^ 150 + 1)).trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (pow_le_pow_left₀ (by positivity) (Real.sqrt_le_iff.2 ⟨x0, hx⟩) 3) (pow_le_pow_left₀ y0 (Real.le_sqrt_of_sq_le hy) 3))
    (by norm_num))) (by positivity))
  rw [sum_mul]
  refine (sum_le_sum fun j _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h2)) fun _ _ _ => by positivity)
  have : (t₁ : ℝ) ≤ 2 ^ 150 := by exact_mod_cast h1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), show (1 / 2 ^ 256 : ℝ) ^ 2 = 1 / 2 ^ 512 by norm_num]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ 1 / 2 ^ 512 by positivity)]
theorem form_le {a u x y : ℝ} (a0 : 0 ≤ a) (u0 : 0 ≤ u) (h : a ≤ x) (h' : u ≤ y) : a ^ 2 + 6 * a * u + 3 * u ^ 2 ≤ x ^ 2 + 6 * x * y + 3 * y ^ 2 := by
  have := a0.trans h
  gcongr
theorem keccak_form {t₁ t₂ k d : ℕ} (h1 : t₁ ≤ 2 ^ 150) (h2 : t₂ ≤ 2 ^ 150) (hk : k ≤ 2 ^ 150) (hd : 512 ≤ d) {a u : ℝ}
    (ha : a = √(1.34 * (t₁ + 1) ^ 3 * (1 / 2 ^ d + 1 / 2 ^ 512)))
    (hu : u = 1.74 * ∑ j ∈ range (t₂ + 1), √(k * (1 / 2 ^ d) + (t₁ + j + 1 : ℕ) * (1 / 2 ^ 512))) :
    a ^ 2 + 6 * a * u + 3 * u ^ 2 ≤ 60 / 2 ^ 62 ∧ (1024 ≤ d → a ^ 2 + 6 * a * u + 3 * u ^ 2 ≤ 30 / 2 ^ 62) := by
  have p : ∀ e ≤ d, (1 / 2 ^ d : ℝ) ≤ 1 / 2 ^ e := fun e h => by gcongr; norm_num
  have k1 : (k : ℝ) ≤ 2 ^ 150 := by exact_mod_cast hk
  have t1 : (t₁ : ℝ) ≤ 2 ^ 150 := by exact_mod_cast h1
  have a0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have u0 : 0 ≤ u := by rw [hu]; positivity
  refine ⟨(form_le a0 u0 (ha ▸ a_small (x := 1.64 / 2 ^ 31) t1 (by positivity) (by positivity) (by linarith [p _ hd])) (hu ▸
    mul_le_mul_of_nonneg_left (u_small (2 ^ 150) (x := 1.7321 * 2 ^ 75) (y := 1.414 * 2 ^ 75) h1 h2 (by
      rw [Nat.cast_pow, Nat.cast_ofNat]; exact mul_le_mul k1 (p _ hd) (by positivity) (by positivity)) (by positivity) (by positivity) (by norm_num) (by norm_num))
      (by norm_num))).trans (by norm_num), fun hd => (form_le a0 u0 (ha ▸ a_small (x := 1.158 / 2 ^ 31) t1 (by positivity) (by positivity)
    (by linarith [p _ hd])) (hu ▸ mul_le_mul_of_nonneg_left (u_small 1 (x := 1.4143 * 2 ^ 75) (y := 2 ^ 75) h1 h2
      ((mul_le_mul k1 (p _ hd) (by positivity) (by positivity)).trans (by norm_num)) (by positivity) (by positivity) (by norm_num)
      (by norm_num)) (by norm_num))).trans (by norm_num)⟩
end QueryEngine.IdealPermModel
