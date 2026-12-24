import Ml87.Pingo.Proof.Stock
import Ml87.Pingo.Proof.Rows
/-! # The bound in numbers -/
set_option exponentiation.threshold 9000
noncomputable section
namespace Ml87.Pingo.Proof
open Real _root_.Pingo Coin

theorem rpow_le_of_pow {x y : ℝ} (n : ℕ) (hn : n ≠ 0) (m : ℤ) (y0 : 0 ≤ y) (e : x * n = m) (h : (2 : ℝ) ^ m ≤ y ^ n) : (2 : ℝ) ^ x ≤ y := by
  refine le_of_pow_le_pow_left₀ hn y0 ?_
  rwa [← rpow_natCast, ← rpow_mul two_pos.le, e, rpow_intCast]
theorem le_rpow_of_pow {x y : ℝ} (n : ℕ) (hn : n ≠ 0) (m : ℤ) (e : x * n = m) (h : y ^ n ≤ (2 : ℝ) ^ m) : y ≤ (2 : ℝ) ^ x := by
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rwa [← rpow_natCast (2 ^ x), ← rpow_mul two_pos.le, e, rpow_intCast]

theorem inNumbers : InNumbers := by
  intro r hr a s q m R x y ha hs hq hm R0 x0 y0 le
  have f8 : (r.1.f : ℝ) ≤ 8 := by
    have := (sized (r := r.1) (b := r.2) hr).corrupt
    exact_mod_cast (by omega : r.1.f ≤ 8)
  have a' : (a : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have s' : (s : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hs
  have q' : (q : ℝ) ≤ 2 ^ 256 := by exact_mod_cast hq
  have m' : (m : ℝ) ≤ 2 ^ 80 := by exact_mod_cast hm
  have yp : 0 < y := lt_of_lt_of_le (by positivity) y0
  refine add_le_add ?_ ?_
  · have e : (2 : ℝ) ^ (-169.9 : ℝ) ≤ 1.072 / 2 ^ 170 := rpow_le_of_pow 10 (by norm_num) (-1699) (by positivity) (by norm_num) (by norm_num)
    have c : ((q : ℝ) + 2 ^ 32 * (m + 2)) / 2 ^ 8000 ≤ 2⁻¹ ^ 202 := by
      rw [div_le_iff₀ (by positivity)]
      refine le_trans (show _ ≤ (2 : ℝ) ^ 257 by linarith) ?_
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    refine le_trans ?_ (le_rpow_of_pow (y := 1.075 / 2 ^ 95) 5 (by norm_num) (-474) (by norm_num) (by norm_num))
    have c0 : 0 ≤ ((q : ℝ) + 2 ^ 32 * (m + 2)) / 2 ^ 8000 := by positivity
    generalize ((q : ℝ) + 2 ^ 32 * (m + 2)) / 2 ^ 8000 = u at c c0
    have : (1 + 2⁻¹ ^ 80) * a * (u + 2⁻¹ ^ 202 + r.1.f * 2 ^ (-169.9 : ℝ)) ≤
        (1 + 2⁻¹ ^ 80) * 2 ^ 72 * (2⁻¹ ^ 202 + 2⁻¹ ^ 202 + 8 * (1.072 / 2 ^ 170)) := by gcongr
    refine (add_le_add_right this _).trans (by norm_num)
  · have c0 : (0 : ℝ) ≤ (q + 2 ^ 27 * m + 4) ^ 2 / 2 ^ 513 := by positivity
    have p : (R * (x + (q + 2 ^ 27 * m + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / 2 ^ 15 : ℝ) ≤ exp (0.00527) * y := by
      refine (rpow_le_rpow (mul_nonneg R0 (add_nonneg x0 c0)) le (by norm_num)).trans ?_
      rw [rpow_sub yp, rpow_one, div_eq_inv_mul, ← rpow_neg yp.le]
      refine mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_nonpos (by positivity) y0 (by norm_num)).trans ?_) yp.le
      rw [rpow_def_of_pos (by positivity), exp_le_exp, log_pow, log_inv]
      push_cast; linarith [log_two_lt_d9]
    have e : eps ^ 2 ≤ 1.52 / 2 ^ 86 := by
      rw [eps, ← rpow_natCast, ← rpow_mul two_pos.le]
      exact rpow_le_of_pow 5 (by norm_num) (-427) (by positivity) (by norm_num) (by norm_num)
    have t : 0.51 * (s : ℝ) * 2 ^ 15 * eps ^ 2 ≤ 0.51 * 2 ^ 64 * 2 ^ 15 * (1.52 / 2 ^ 86) := by gcongr
    refine (mul_le_mul_of_nonneg_left p (exp_pos _).le).trans ?_
    rw [← mul_assoc, ← exp_add, rpow_def_of_pos two_pos]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) yp.le
    norm_num at t ⊢
    linarith [log_two_gt_d9]
end Ml87.Pingo.Proof
