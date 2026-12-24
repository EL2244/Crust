import Pingo.Bound.Statement.Figures
import Glaze.Proof.Figures
/-! # Pingo: bounds on the constants

Powers of two with decimal exponents are bounded by integer powers of rationals. -/
set_option exponentiation.threshold 7000
noncomputable section
namespace Pingo.Bound.Proof
open Real
open Glaze.Terms (bits es)
open Glaze.Proof
open Pingo.Scores (cutFactor cut)
open Pingo.Coin (eps)

theorem bits_up {x c : ℝ} (n k m : ℕ) (hk : k ≠ 0) (hx : (x - n) * k = m) (hc : 0 ≤ c) (h : 1 / 2 ^ m ≤ c ^ k) :
    bits x ≤ c / 2 ^ n := by
  have b := bits_le (x := x - n) k m hk hx hc h
  rw [show x = n + (x - n) by ring, bits_add, bits_nat, one_div, mul_comm, div_eq_mul_inv]
  gcongr

theorem bits_low {x c : ℝ} (n k m : ℕ) (hk : k ≠ 0) (hx : (x - n) * k = m) (h : c ^ k ≤ 1 / 2 ^ m) :
    c / 2 ^ n ≤ bits x := by
  have b := le_bits (x := x - n) k m hk hx h
  rw [show x = n + (x - n) by ring, bits_add, bits_nat, one_div, mul_comm, div_eq_mul_inv]
  gcongr

theorem bits_num (n : ℕ) [n.AtLeastTwo] : bits ofNat(n) = 1 / 2 ^ (ofNat(n) : ℕ) := bits_nat n
theorem bits_floor {x : ℝ} (n : ℕ) (h : (n : ℝ) ≤ x) : bits x ≤ 1 / 2 ^ n := (bits_anti h).trans_eq (bits_nat n)
theorem bits_ceil {x : ℝ} (n : ℕ) (h : x ≤ n) : 1 / 2 ^ n ≤ bits x := (bits_nat n).symm.trans_le (bits_anti h)
theorem bits_lt_one {x : ℝ} (h : 0 < x) : bits x < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
theorem two_rpow (x : ℝ) : (2 : ℝ) ^ x = bits (-x) := by rw [bits, neg_neg]

theorem up_254_9 : bits 254.9 ≤ 0.5359 / 2 ^ 254 := bits_up 254 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem low_254_9 : 0.5358 / 2 ^ 254 ≤ bits 254.9 := bits_low 254 10 9 (by norm_num) (by norm_num) (by norm_num)
theorem up_251_8 : bits 251.8 ≤ 0.5744 / 2 ^ 251 := bits_up 251 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem low_251_8 : 0.5743 / 2 ^ 251 ≤ bits 251.8 := bits_low 251 5 4 (by norm_num) (by norm_num) (by norm_num)
theorem up_250_7 : bits 250.7 ≤ 0.6156 / 2 ^ 250 := bits_up 250 10 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem low_250_7 : 0.6155 / 2 ^ 250 ≤ bits 250.7 := bits_low 250 10 7 (by norm_num) (by norm_num) (by norm_num)
theorem low_250_69 : 0.6198 / 2 ^ 250 ≤ bits 250.69 := bits_low 250 100 69 (by norm_num) (by norm_num) (by norm_num)
theorem low_126_5 : 0.707 / 2 ^ 126 ≤ bits 126.5 := bits_low 126 2 1 (by norm_num) (by norm_num) (by norm_num)
theorem up_92_43 : bits 92.43 ≤ 0.7579 / 2 ^ 92 :=
  (bits_anti (x := 92.4) (by norm_num)).trans (bits_up 92 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
theorem low_90_8 : 0.5743 / 2 ^ 90 ≤ bits 90.8 := bits_low 90 5 4 (by norm_num) (by norm_num) (by norm_num)
theorem up_81_6 : bits 81.6 ≤ 0.6598 / 2 ^ 81 := bits_up 81 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem low_81_6 : 0.6597 / 2 ^ 81 ≤ bits 81.6 := bits_low 81 5 3 (by norm_num) (by norm_num) (by norm_num)
theorem low_14_48 : 0.7169 / 2 ^ 14 ≤ bits 14.48 := bits_low 14 25 12 (by norm_num) (by norm_num) (by norm_num)
theorem up_13_9 : bits 13.9 ≤ 0.5359 / 2 ^ 13 := bits_up 13 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem low_13_9 : 0.5358 / 2 ^ 13 ≤ bits 13.9 := bits_low 13 10 9 (by norm_num) (by norm_num) (by norm_num)

theorem low_77_6 : 0.7578 * 2 ^ 78 ≤ (2 : ℝ) ^ (77.6 : ℝ) := by
  have h : 0.7578 ≤ bits 0.4 := le_bits 5 2 (by norm_num) (by norm_num) (by norm_num)
  rw [show (77.6 : ℝ) = -0.4 + (78 : ℕ) by norm_num, rpow_add two_pos, rpow_natCast]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem edge_le : (2 : ℝ) ^ (77.6 : ℝ) * bits 86.9 ≤ bits 9 := by
  rw [two_rpow, ← bits_add]; exact bits_anti (by norm_num)

theorem eps_eq : eps = bits 42.7 := rfl
theorem eps_pos : 0 < eps := bits_pos _
theorem eps_sq : eps ^ 2 ≤ 0.7579 / 2 ^ 85 := by
  rw [eps_eq, bits_pow]; exact bits_up 85 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem one_le_cut : 1 ≤ cutFactor := by rw [cutFactor, cut]; norm_num
theorem cut_le : cutFactor ≤ 1 + 1.0001 / 2 ^ 86 := by rw [cutFactor, cut]; norm_num
theorem cut_le_exp : cutFactor ≤ exp (1.0001 / 2 ^ 86) := cut_le.trans (by linarith [add_one_le_exp (1.0001 / 2 ^ 86 : ℝ)])

theorem pow_le_exp {x c : ℝ} (x0 : 0 ≤ x) (h : x ≤ exp c) (n : ℕ) : x ^ n ≤ exp (n * c) :=
  (pow_le_pow_left₀ x0 h n).trans_eq (exp_nat_mul c n).symm

theorem entries_eq : entries = 311 := by simp [entries, table, Fin.sum_univ_succ]
theorem proofSum_eq : proofSum = 304.08 := by simp [proofSum, table, Fin.sum_univ_succ]; norm_num
theorem halvedSum_le : halvedSum ≤ 167.0405 := by simp [halvedSum, table, Fin.sum_univ_succ]; norm_num
theorem le_halvedSum : 167.04 ≤ halvedSum := by simp [halvedSum, table, Fin.sum_univ_succ]; norm_num

/-! ## The tails -/

theorem choose_pow_le (n : ℕ) {k : ℕ} (k0 : k ≠ 0) {p c : ℝ} (p0 : 0 ≤ p) (h : n * p ≤ c) :
    n.choose k * p ^ k ≤ (c * exp 1 / k) ^ k := by
  have a : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := Nat.choose_le_pow_div k n
  have b : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ exp 1 ^ k := by
    rw [← exp_nat_mul, mul_one]; exact pow_div_factorial_le_exp (k : ℝ) k.cast_nonneg k
  have c0 : 0 ≤ c := le_trans (by positivity) h
  calc n.choose k * p ^ k ≤ (n : ℝ) ^ k / (k.factorial : ℝ) * p ^ k := by gcongr
    _ = (n * p) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ c ^ k / (k.factorial : ℝ) := by gcongr
    _ = (c / k) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [div_pow]; field_simp
    _ ≤ (c / k) ^ k * exp 1 ^ k := by gcongr
    _ = _ := by rw [← mul_pow]; congr 1; ring

theorem choose_le (n : ℕ) {p : ℝ} (p0 : 0 ≤ p) (h : n * p ≤ 0.28) : n.choose 65 * p ^ 65 ≤ (0.28 * exp 1 / 65) ^ 65 :=
  choose_pow_le n (k := 65) (by norm_num) p0 h

theorem heavy_lt : (0.28 * exp 1 / 65) ^ 65 < bits 417 := by
  rw [bits_lit]
  calc (0.28 * exp 1 / 65) ^ 65 ≤ (0.28 * 2.7182818286 / 65 : ℝ) ^ 65 := by gcongr; exact exp_one_lt_d9.le
    _ < _ := by norm_num

theorem stops_range : 0.9998 / 2 ^ 10 ≤ stops ∧ stops ≤ 1 / 2 ^ 10 := by
  have q0 : ((Common.q : ℕ) : ℝ) = 8380417 := by norm_num [Common.q]
  have a : (1 : ℝ) + (1536 : ℕ) * (-(1 / 8380417)) ≤ (1 + -(1 / 8380417)) ^ 1536 := one_add_mul_le_pow (by norm_num) 1536
  have b : (1 - 1 / 8380417 : ℝ) ^ 1536 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [← sub_eq_add_neg] at a
  have e1 := one_le_es
  have e2 : es ≤ 1.000001 := by rw [es, bits_lit]; norm_num
  rw [stops, q0, bits_lit]
  generalize (1 - 1 / 8380417 : ℝ) ^ 1536 = u at a b
  constructor
  · rw [le_div_iff₀ (by linarith)]; norm_num at a ⊢; linarith
  · rw [div_le_iff₀ (by linarith)]; norm_num at a ⊢; linarith

theorem loopFails_range : 0 ≤ loopFails ∧ loopFails < bits 369 := by
  obtain ⟨a, b⟩ := stops_range
  have c : 0 ≤ 1 - stops := by linarith [show (1 : ℝ) / 2 ^ 10 ≤ 1 by norm_num]
  refine ⟨pow_nonneg c _, (pow_le_exp c (c := -stops) (by linarith [add_one_le_exp (-stops)]) _).trans_lt ?_⟩
  rw [bits_eq_exp, exp_lt_exp]
  have := log_two_lt_d9
  push_cast
  linarith

theorem tails : Tails := ⟨fun n _ => choose_le n, heavy_lt, loopFails_range⟩

end Pingo.Bound.Proof
