import LowerBounds.Rounds.Proof.BalanceTail
import LowerBounds.Rounds.Proof.Level
/-! # The numbers behind the balance of SampleInBall

There are $2^{384}$ hash values and $B \approx 2^{225.35}$ challenges, so each challenge expects $2^{384}/B \ge 2^{158}$
hash values. The three tails below are each below $2^{-2000}$. -/
noncomputable section
namespace LowerBounds.Rounds
open Real
set_option exponentiation.threshold 600

theorem ball49_bounds : (2 : ℝ) ^ 225 ≤ ballSize 49 ∧ (ballSize 49 : ℝ) ≤ 2 ^ 226 := by
  constructor
  · have : 2 ^ 225 ≤ ballSize 49 := by rw [ball49]; decide +kernel
    exact_mod_cast this
  · have : ballSize 49 ≤ 2 ^ 226 := by rw [ball49]; decide +kernel
    exact_mod_cast this

theorem exp_sub_le {s : ℝ} (h : |s| ≤ 1) : exp s - 1 ≤ s + s ^ 2 := by
  have := abs_le.1 (abs_exp_sub_one_sub_id_le h); linarith

/-- Too many hash values for one challenge. -/
theorem upper_small {N B q : ℝ} {n : ℕ} (hn : (n : ℝ) = N) (hB : 0 < B) (hq0 : 0 ≤ q) (hq : q ≤ 1 / B)
    (hr : 2 ^ 158 ≤ N / B) :
    (1 + q * (exp 0.00045 - 1)) ^ n / exp (0.00045 * (1.0009 * (N / B))) ≤ 1 / 2 ^ 2000 := by
  have e0 : 0 ≤ exp 0.00045 - 1 := by linarith [add_one_le_exp (0.00045 : ℝ)]
  have e1 := exp_sub_le (s := 0.00045) (by norm_num [abs_of_pos])
  have hN : 0 ≤ N := by rw [← hn]; positivity
  have step1 := pow_le_exp (x := q * (exp 0.00045 - 1)) (by positivity) n
  have step2 : (n : ℝ) * (q * (exp 0.00045 - 1)) ≤ N / B * (0.00045 + 0.00045 ^ 2) := by
    rw [hn]
    calc N * (q * (exp 0.00045 - 1)) ≤ N * (1 / B * (0.00045 + 0.00045 ^ 2)) := by gcongr
      _ = _ := by ring
  rw [div_le_iff₀ (exp_pos _)]
  calc (1 + q * (exp 0.00045 - 1)) ^ n ≤ exp (N / B * (0.00045 + 0.00045 ^ 2)) := step1.trans (exp_le_exp.2 step2)
    _ = exp (-(N / B * 2.025e-7)) * exp (0.00045 * (1.0009 * (N / B))) := by rw [← exp_add]; ring_nf
    _ ≤ _ := by
      gcongr
      exact exp_neg_le 2000 (by nlinarith)

/-- Too few hash values for one challenge. -/
theorem lower_small {N B q m : ℝ} {n : ℕ} (hn : (n : ℝ) = N) (hB : 1 ≤ B) (hq : q = (1 - m) / B) (hm0 : 0 ≤ m)
    (hm : m ≤ 1 / 2 ^ 340) (hr : 2 ^ 158 ≤ N / B) :
    (1 + q * (exp (-0.0005) - 1)) ^ n * exp (0.0005 * (0.999 * (N / B))) ≤ 1 / 2 ^ 2000 := by
  have hB0 : 0 < B := by linarith
  have hm1 : m ≤ 1 := hm.trans (by norm_num)
  have hq0 : 0 ≤ q := by rw [hq]; exact div_nonneg (by linarith) hB0.le
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hB0]; linarith
  have e0 : exp (-0.0005) - 1 ≤ 0 := by linarith [exp_le_one_iff.2 (show (-0.0005 : ℝ) ≤ 0 by norm_num)]
  have e1 : exp (-0.0005) - 1 ≤ -0.0005 + 0.0005 ^ 2 := by
    have := exp_sub_le (s := -0.0005) (by norm_num [abs_of_neg]); nlinarith
  have e2 : -1 ≤ exp (-0.0005) - 1 := by linarith [exp_pos (-0.0005 : ℝ)]
  have h1 : 0 ≤ 1 + q * (exp (-0.0005) - 1) := by nlinarith
  have hN : 0 ≤ N := by rw [← hn]; positivity
  have step2 : (n : ℝ) * (q * (exp (-0.0005) - 1)) ≤ N / B * ((1 - m) * (-0.0005 + 0.0005 ^ 2)) := by
    rw [hn, hq]
    have : 0 ≤ N * ((1 - m) / B) := by positivity
    calc N * ((1 - m) / B * (exp (-0.0005) - 1)) = N * ((1 - m) / B) * (exp (-0.0005) - 1) := by ring
      _ ≤ N * ((1 - m) / B) * (-0.0005 + 0.0005 ^ 2) := mul_le_mul_of_nonneg_left e1 this
      _ = _ := by ring
  have step3 : N / B * ((1 - m) * (-0.0005 + 0.0005 ^ 2)) + 0.0005 * (0.999 * (N / B)) ≤ -(N / B * 2.4e-7) := by
    have hm' : m ≤ 1e-5 := hm.trans (by norm_num)
    have : (1 - m) * (-0.0005 + 0.0005 ^ 2) + 0.0005 * 0.999 ≤ -2.4e-7 := by nlinarith
    nlinarith
  calc (1 + q * (exp (-0.0005) - 1)) ^ n * exp (0.0005 * (0.999 * (N / B)))
      ≤ exp (N / B * ((1 - m) * (-0.0005 + 0.0005 ^ 2))) * exp (0.0005 * (0.999 * (N / B))) := by
        gcongr; exact (pow_le_exp h1 n).trans (exp_le_exp.2 step2)
    _ ≤ exp (-(N / B * 2.4e-7)) := by rw [← exp_add]; exact exp_le_exp.2 step3
    _ ≤ _ := exp_neg_le 2000 (by nlinarith)

/-- Too many hash values whose stream runs out. -/
theorem fail_small {N B m : ℝ} {n : ℕ} (hn : (n : ℝ) = N) (hN : N = 2 ^ 384) (hm0 : 0 ≤ m)
    (hm : m ≤ 1 / 2 ^ 340) (hr : 2 ^ 158 ≤ N / B) :
    (1 + m * (exp 1 - 1)) ^ n / exp (1 * (0.0001 * (N / B))) ≤ 1 / 2 ^ 2000 := by
  have e0 : 0 ≤ exp 1 - 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have e1 : exp 1 - 1 ≤ 2 := by linarith [exp_one_lt_d9]
  have step2 : (n : ℝ) * (m * (exp 1 - 1)) ≤ 2 ^ 45 := by
    rw [hn, hN]
    calc (2 : ℝ) ^ 384 * (m * (exp 1 - 1)) ≤ 2 ^ 384 * (1 / 2 ^ 340 * 2) := by gcongr
      _ = 2 ^ 45 := by norm_num
  rw [div_le_iff₀ (exp_pos _)]
  calc (1 + m * (exp 1 - 1)) ^ n ≤ exp (2 ^ 45) := (pow_le_exp (by positivity) n).trans (exp_le_exp.2 step2)
    _ = exp (-(1 * (0.0001 * (N / B)) - 2 ^ 45)) * exp (1 * (0.0001 * (N / B))) := by rw [← exp_add]; ring_nf
    _ ≤ _ := by
      gcongr
      exact exp_neg_le 2000 (by nlinarith)

end LowerBounds.Rounds
