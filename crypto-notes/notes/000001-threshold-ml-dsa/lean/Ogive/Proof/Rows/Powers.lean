import Ogive.Proof.Rows.Sampled
import Common.Hops.Proof.On
/-! # Powers under 1 -/
noncomputable section
namespace Ogive.Ints
open Real
open Rime.Constants (ec one_le_ec)
variable {x y c p : ℝ}

/-- A power from 1/2 to 1 is monotone up to a bound that is not negative. -/
theorem rpow_mono (h : x ≤ y) (y0 : 0 ≤ y) (p0 : 1 / 2 ≤ p) (p1 : p ≤ 1) : x ^ p ≤ y ^ p := by
  rcases le_or_gt 0 x with x0 | x0
  · exact rpow_le_rpow x0 h (by linarith)
  · rw [rpow_def_of_neg x0]
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)) (rpow_nonneg y0 _) <;>
      nlinarith [pi_pos]
theorem mul_rpow_le (c1 : 1 ≤ c) (x0 : 0 ≤ x) (p1 : p ≤ 1) : (c * x) ^ p ≤ c * x ^ p := by
  rw [mul_rpow (by linarith) x0]
  exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le c1 p1) (rpow_nonneg x0 _)
theorem mul_le_of (c0 : 0 ≤ c) {c' : ℝ} (h : c ≤ c') (hx : x ≤ y) (y0 : 0 ≤ y) : c * x ≤ c' * y :=
  (mul_le_mul_of_nonneg_left hx c0).trans (mul_le_mul_of_nonneg_right h y0)
theorem rpow_tiny (n : ℕ) (x0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ (n + 1)) (hp : n / (n + 1 : ℝ) ≤ p) : x ^ p ≤ 1 / 2 ^ n := by
  have n0 : (0 : ℝ) < n + 1 := by positivity
  refine (rpow_le_rpow x0 h (le_trans (by positivity) hp)).trans ?_
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two]
  refine two_rpow_le ?_
  rw [div_le_iff₀ n0] at hp
  push_cast; linarith
theorem ec_pow {n : ℕ} (h : (n : ℝ) ≤ 2 ^ 73) : 1 ≤ ec ^ n ∧ ec ^ n ≤ 1 + 1 / 2 ^ 35 :=
  ⟨one_le_pow₀ one_le_ec, (Rime.Num.pow_near (z := 1.01 / 2 ^ 36) (by linarith [one_le_ec]) Rime.Num.ec_close
    ((mul_le_mul_of_nonneg_right h (by norm_num)).trans (by norm_num)) (by norm_num) (by norm_num)).trans (by norm_num)⟩
theorem exp_le_inv (h : x ≤ y) (y0 : 0 ≤ y) (y1 : y < 1) : exp x ≤ 1 / (1 - y) :=
  (exp_le_exp.2 h).trans (exp_bound_div_one_sub_of_interval y0 y1)
/-- Fresh inputs cost little while the count of calls is at most 2^256. -/
theorem fresh_small {m n : ℕ} (hm : (m : ℝ) ≤ 2 ^ 70) (hn : n ≤ 2 ^ 256) :
    0 ≤ (m : ℝ) * (n + 2 ^ 12 * m) / 2 ^ 830 ∧ (m : ℝ) * (n + 2 ^ 12 * m) / 2 ^ 830 ≤ 1 / 2 ^ 301 := by
  have n' : (n : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hn
  refine ⟨by positivity, le_trans (div_le_div₀ (by positivity) (mul_le_mul hm (add_le_add n' (mul_le_mul_of_nonneg_left hm (by positivity)))
    (by positivity) (by positivity)) (by positivity) (pow_le_pow_right₀ one_le_two (show 700 ≤ 830 by norm_num))) ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), show (700 : ℕ) = 399 + 301 from rfl, pow_add, one_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (399 : ℕ) = 200 + 199 from rfl, pow_add]; norm_num
end Ogive.Ints
