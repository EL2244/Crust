import Common.Regularity.Proof.NumSpan

/-! # The envelopes bound the character sums of the pieces

Each proof has three ranges of frequencies. The smallest use a bound on the sine by its series, the middle ones use
the bound 1/sin(theta) with the size of the failing values, and the large ones use 1/sin(theta) alone. -/

noncomputable section
namespace Common.Regularity.Num
open Classical Finset Real

theorem sin_le_series {v c : ℝ} (h0 : 0 ≤ v) (hv : v ≤ c) (hc : c ≤ 1) : sin v ≤ c - c ^ 3 / 6 + c ^ 5 / 100 := by
  have c0 : 0 ≤ c := h0.trans hv
  have h1 : sin v ≤ sin c := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three]) hv
  have h2 := (abs_le.1 (sin_bound (x := c) (by rwa [abs_of_nonneg c0]))).2
  rw [abs_of_nonneg c0] at h2
  linarith

theorem ang_mul_le (n w : ℕ) : ang n * w ≤ 3.141593 * n / 8380417 * w := by
  unfold ang; gcongr; exact pi_lt_d6.le

/-- Two sines of angles with a sum of at most pi add up to at most twice the sine of the mean angle. -/
theorem abs_sin_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ π) :
    |sin a| + |sin b| ≤ 2 * sin ((a + b) / 2) := by
  rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi ha (by linarith)),
    abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hb (by linarith)), sin_add_sin]
  exact mul_le_of_le_one_right (mul_nonneg two_pos.le (sin_nonneg_of_nonneg_of_le_pi (by linarith)
    (by linarith [pi_pos]))) (cos_le_one _)

theorem realY {n : ℕ} (hn : n ≤ 4190208) {P S R : ℝ} (P0 : 0 ≤ P) (S0 : 0 ≤ S)
    (hP : P * sin (ang n) = |sin (ang n * (1048183 : ℕ))|) (hS : S * sin (ang n) ≤ 1) (hc : P ≤ 1048183)
    (hR : R ≤ 393) (hR' : R ≤ S + P) : P + R ≤ 1048576 * phiY n := by
  have hP1 : P * sin (ang n) ≤ 1 := hP.trans_le (abs_sin_le_one _)
  unfold phiY
  split_ifs with h2 h14
  · have low := mul_le_mul_of_nonneg_left (sin_ang_small (n := n) (by omega)) P0
    have a0 : 0 ≤ ang n * (1048183 : ℕ) := mul_nonneg (ang_nonneg n) (Nat.cast_nonneg _)
    have n2 : (n : ℝ) ≤ 2 := by exact_mod_cast h2
    have c1 : 3.141593 * n / 8380417 * (1048183 : ℕ) ≤ (1 : ℝ) := by push_cast; linarith
    have up := sin_le_series a0 (ang_mul_le n 1048183) c1
    rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi a0
      (((ang_mul_le n 1048183).trans c1).trans (by linarith [pi_gt_three])))] at hP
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

theorem realW {n : ℕ} (hn : n ≤ 4190208) {n₁ n₂ : ℕ} (hsum : n₁ + n₂ = 523383) {C P₁ P₂ P S R : ℝ}
    (hC : 523776 ≤ C) (hC' : C ≤ 523777) (P10 : 0 ≤ P₁) (P20 : 0 ≤ P₂) (P0 : 0 ≤ P) (S0 : 0 ≤ S)
    (h1 : P₁ * sin (ang n) = |sin (ang n * n₁)|) (h2 : P₂ * sin (ang n) = |sin (ang n * n₂)|)
    (hP : P * sin (ang n) ≤ 1) (hS : S * sin (ang n) ≤ 1) (hc : P₁ + P₂ ≤ 523383)
    (hR : R ≤ C - 523383) (hR' : R ≤ S + P) : R + P₁ + P₂ ≤ C * phiW n := by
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
    have e : ang n * n₁ + ang n * n₂ = ang n * (523383 : ℕ) := by rw [← mul_add, ← Nat.cast_add, hsum]
    have c1 : 3.141593 * n / 8380417 * (523383 : ℕ) / 2 ≤ (1 : ℝ) := by push_cast; linarith
    have hi := ang_mul_le n 523383
    have a0 : 0 ≤ ang n * (523383 : ℕ) := mul_nonneg (ang_nonneg n) (Nat.cast_nonneg _)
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

end Common.Regularity.Num

namespace Common.Regularity
open _root_.Common.Regularity.Num

theorem envY : EnvY := by
  intro a b h x
  have hp : 1048183 ≤ q := by norm_num [q]
  have hs : 1048576 ≤ q := by norm_num [q]
  refine realY (size_le x) (norm_nonneg _) (norm_nonneg _) (norm_hat_span b hp x) (norm_hat_span_mul_le a hs x) ?_ ?_
    (norm_hat_sdiff h x)
  · simpa only [card_span b hp, Nat.cast_ofNat] using norm_hat_le_card (span b 1048183) x
  · exact (norm_hat_rest hs (by norm_num) h x).trans (by norm_num)

theorem envW : EnvW := by
  intro a b C n₁ n₂ hC hsum h x
  have hp : 523383 ≤ q := by norm_num [q]
  have hs : C ≤ q := by simp only [q]; omega
  have h1 : n₁ ≤ q := by simp only [q]; omega
  have h2 : n₂ ≤ q := by simp only [q]; omega
  refine realW (size_le x) hsum (by exact_mod_cast (show 523776 ≤ C by omega))
    (by exact_mod_cast (show C ≤ 523777 by omega)) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_hat_span b h1 x) (norm_hat_span (b + n₁) h2 x) (norm_hat_span_mul_le b hp x) (norm_hat_span_mul_le a hs x)
    ?_ ?_ (norm_hat_sdiff h x)
  · have e1 := norm_hat_le_card (span b n₁) x
    have e2 := norm_hat_le_card (span (b + n₁) n₂) x
    rw [card_span _ h1] at e1
    rw [card_span _ h2] at e2
    have : (n₁ : ℝ) + n₂ = 523383 := by exact_mod_cast hsum
    linarith
  · exact (norm_hat_rest hs (by omega) h x).trans (by norm_num)

theorem Num.phiY_range (n : ℕ) : 0 ≤ phiY n ∧ phiY n ≤ 1 := by
  unfold phiY
  split_ifs with h2 h14
  · interval_cases n <;> norm_num
  · norm_num
  · have : (15 : ℝ) ≤ n := by exact_mod_cast (show 15 ≤ n by omega)
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

theorem Num.phiW_range (n : ℕ) : 0 ≤ phiW n ∧ phiW n ≤ 1 := by
  unfold phiW
  split_ifs with h10 h35
  · interval_cases n <;> norm_num
  · norm_num
  · have : (36 : ℝ) ≤ n := by exact_mod_cast (show 36 ≤ n by omega)
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩

theorem shapes : Shapes := by
  refine ⟨⟨by simp [psiY, phiY], fun x => phiY_range _⟩, ⟨by simp [psiW, phiW], fun x => phiW_range _⟩, fun x h => ?_⟩
  have : (2047 : ℝ) ≤ x.valMinAbs.natAbs := by exact_mod_cast h
  rw [psiW, phiW, if_neg (by omega), if_neg (by omega), div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end Common.Regularity
