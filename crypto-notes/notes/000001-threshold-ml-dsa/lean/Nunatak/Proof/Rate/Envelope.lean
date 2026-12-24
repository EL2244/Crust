import Common.Regularity.Proof.NumEnv
/-! # Envelopes for the windows of an attempt

The envelopes `psiY` and `psiW` bound the character sums of the pieces also for windows a little narrower than the stock
signer's: 1,047,125 values in the range of a coefficient of the nonce, and 523,301 values in a cell, cut into two intervals.
The proofs follow those for the stock windows, in three ranges of frequencies. -/
noncomputable section
namespace Nunatak.Protocol.RateProof
open Classical Finset Real Common Common.Regularity Common.Regularity.Num

theorem realZ {n : ℕ} (hn : n ≤ 4190208) {P S R : ℝ} (P0 : 0 ≤ P) (S0 : 0 ≤ S)
    (hP : P * sin (ang n) = |sin (ang n * (1047125 : ℕ))|) (hS : S * sin (ang n) ≤ 1) (hc : P ≤ 1047125)
    (hR : R ≤ 1451) (hR' : R ≤ S + P) : P + R ≤ 1048576 * phiY n := by
  have hP1 : P * sin (ang n) ≤ 1 := hP.trans_le (abs_sin_le_one _)
  unfold phiY
  split_ifs with h2 h14
  · have low := mul_le_mul_of_nonneg_left (sin_ang_small (n := n) (by omega)) P0
    have a0 : 0 ≤ ang n * (1047125 : ℕ) := mul_nonneg (ang_nonneg n) (Nat.cast_nonneg _)
    have n2 : (n : ℝ) ≤ 2 := by exact_mod_cast h2
    have c1 : 3.141593 * n / 8380417 * (1047125 : ℕ) ≤ (1 : ℝ) := by push_cast; linarith
    have up := sin_le_series a0 (ang_mul_le n 1047125) c1
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi a0
      (((ang_mul_le n 1047125).trans c1).trans (by linarith [pi_gt_three])))] at hP
    rw [← hP] at up
    have key := low.trans up
    clear low up hP hP1 hS a0 c1 n2
    interval_cases n <;> norm_num at key ⊢ <;> linarith
  · have low := (mul_le_mul_of_nonneg_left (sin_ang_small (n := n) (by omega)) P0).trans hP1
    have n3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have : P * (3.14159 * 3 / 8380417) ≤ 1 := le_trans (by gcongr) low
    norm_num at this ⊢
    linarith
  · have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have lP := (mul_le_mul_of_nonneg_left (sin_ang_ge hn) P0).trans hP1
    have lS := (mul_le_mul_of_nonneg_left (sin_ang_ge hn) S0).trans hS
    rw [mul_div_assoc', le_div_iff₀ n0]
    have : (P + R) * n ≤ (P + (S + P)) * n := by gcongr
    nlinarith

theorem realR {n : ℕ} (hn : n ≤ 4190208) {n₁ n₂ : ℕ} (hsum : n₁ + n₂ = 523301) {C P₁ P₂ P S R : ℝ}
    (hC : 523776 ≤ C) (hC' : C ≤ 523777) (P10 : 0 ≤ P₁) (P20 : 0 ≤ P₂) (P0 : 0 ≤ P) (S0 : 0 ≤ S)
    (h1 : P₁ * sin (ang n) = |sin (ang n * n₁)|) (h2 : P₂ * sin (ang n) = |sin (ang n * n₂)|)
    (hP : P * sin (ang n) ≤ 1) (hS : S * sin (ang n) ≤ 1) (hc : P₁ + P₂ ≤ 523301)
    (hR : R ≤ C - 523301) (hR' : R ≤ S + P) : R + P₁ + P₂ ≤ C * phiW n := by
  have both : (P₁ + P₂) * sin (ang n) = |sin (ang n * n₁)| + |sin (ang n * n₂)| := by rw [add_mul, h1, h2]
  have two : (P₁ + P₂) * sin (ang n) ≤ 2 := by
    rw [both]; linarith [abs_sin_le_one (ang n * n₁), abs_sin_le_one (ang n * n₂)]
  have Q0 : 0 ≤ P₁ + P₂ := add_nonneg P10 P20
  rw [add_assoc]
  generalize P₁ + P₂ = Q at *
  unfold phiW
  split_ifs with h10 h35
  · have low := mul_le_mul_of_nonneg_left (sin_ang_small (n := n) (by omega)) Q0
    have n10 : (n : ℝ) ≤ 10 := by exact_mod_cast h10
    have e : ang n * n₁ + ang n * n₂ = ang n * (523301 : ℕ) := by rw [← mul_add, ← Nat.cast_add, hsum]
    have c1 : 3.141593 * n / 8380417 * (523301 : ℕ) / 2 ≤ (1 : ℝ) := by push_cast; linarith
    have hi := ang_mul_le n 523301
    have a0 : 0 ≤ ang n * (523301 : ℕ) := mul_nonneg (ang_nonneg n) (Nat.cast_nonneg _)
    have hi2 := div_le_div_of_nonneg_right hi two_pos.le
    have u2 := (div_le_one two_pos).1 (hi2.trans c1)
    have sum := abs_sin_add (mul_nonneg (ang_nonneg n) (Nat.cast_nonneg n₁))
      (mul_nonneg (ang_nonneg n) (Nat.cast_nonneg n₂)) (e.trans_le (u2.trans two_le_pi))
    rw [e, ← both] at sum
    have up := sin_le_series (div_nonneg a0 two_pos.le) hi2 c1
    have key := low.trans (sum.trans (mul_le_mul_of_nonneg_left up two_pos.le))
    clear low up sum both two h1 h2 hP hS a0 c1 n10 hi e hi2 u2
    interval_cases n <;> norm_num at key ⊢ <;> linarith
  · have low := (mul_le_mul_of_nonneg_left (sin_ang_small (n := n) (by omega)) Q0).trans two
    have n11 : (11 : ℝ) ≤ n := by exact_mod_cast (show 11 ≤ n by omega)
    have : Q * (3.14159 * 11 / 8380417) ≤ 2 := le_trans (by gcongr) low
    norm_num at this ⊢
    linarith
  · have n0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have lQ := (mul_le_mul_of_nonneg_left (sin_ang_ge hn) Q0).trans two
    have lP := (mul_le_mul_of_nonneg_left (sin_ang_ge hn) P0).trans hP
    have lS := (mul_le_mul_of_nonneg_left (sin_ang_ge hn) S0).trans hS
    rw [mul_div_assoc', le_div_iff₀ n0]
    have : (R + Q) * n ≤ (S + P + Q) * n := by gcongr
    nlinarith

/-- The range of a coefficient of the nonce, cut into a window and the rest. -/
theorem envZ (a b : ℤ) (h : span b 1047125 ⊆ span a 1048576) (x : Fq) :
    ‖hat (span b 1047125) x‖ + ‖hat (span a 1048576 \ span b 1047125) x‖ ≤ 1048576 * psiY x := by
  have hp : 1047125 ≤ q := by norm_num [q]
  have hs : 1048576 ≤ q := by norm_num [q]
  refine realZ (size_le x) (norm_nonneg _) (norm_nonneg _) (norm_hat_span b hp x) (norm_hat_span_mul_le a hs x) ?_ ?_
    (norm_hat_sdiff h x)
  · simpa only [card_span b hp, Nat.cast_ofNat] using norm_hat_le_card (span b 1047125) x
  · exact (norm_hat_rest hs (by norm_num) h x).trans (by norm_num)

/-- A cell, cut into the values outside a window and two intervals that make up the window. -/
theorem envR (a b : ℤ) (C n₁ n₂ : ℕ) (hC : C = 523776 ∨ C = 523777) (hsum : n₁ + n₂ = 523301)
    (h : span b 523301 ⊆ span a C) (x : Fq) :
    ‖hat (span a C \ span b 523301) x‖ + ‖hat (span b n₁) x‖ + ‖hat (span (b + n₁) n₂) x‖ ≤ C * psiW x := by
  have hp : 523301 ≤ q := by norm_num [q]
  have hs : C ≤ q := by simp only [q]; omega
  have h1 : n₁ ≤ q := by simp only [q]; omega
  have h2 : n₂ ≤ q := by simp only [q]; omega
  refine realR (size_le x) hsum (by exact_mod_cast (show 523776 ≤ C by omega))
    (by exact_mod_cast (show C ≤ 523777 by omega)) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_hat_span b h1 x) (norm_hat_span (b + n₁) h2 x) (norm_hat_span_mul_le b hp x) (norm_hat_span_mul_le a hs x)
    ?_ ?_ (norm_hat_sdiff h x)
  · have e1 := norm_hat_le_card (span b n₁) x
    have e2 := norm_hat_le_card (span (b + n₁) n₂) x
    rw [card_span _ h1] at e1
    rw [card_span _ h2] at e2
    have : (n₁ : ℝ) + n₂ = 523301 := by exact_mod_cast hsum
    linarith
  · exact (norm_hat_rest hs (by omega) h x).trans (by norm_num)
end Nunatak.Protocol.RateProof
