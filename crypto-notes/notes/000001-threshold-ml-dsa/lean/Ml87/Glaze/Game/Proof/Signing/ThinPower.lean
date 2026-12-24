import Ml87.Glaze.MoulinMajority.Live.Hints.Proof.SmoothCert
-- A copy of `Glaze.Game.Proof.Signing.ThinPower` at the constants of ML-DSA-87.
/-! # Sums of powers of the periodic Gaussian -/
noncomputable section
namespace Glaze.Game.Signing.Dropped
open Real Finset Common Common.Smoothing

theorem add_pow_le_three {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (m : ℕ) : (a + b) ^ m ≤ a ^ m + b * 3 ^ m := by
  induction m with
  | zero => simpa using b0
  | succ m ih =>
    have h1 : a ^ m ≤ 1 := pow_le_one₀ a0 a1
    have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h4 := mul_le_mul_of_nonneg_right ih (add_nonneg a0 b0)
    have h5 : b * 3 ^ m * (a + b) ≤ b * 3 ^ m * 2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : a ^ m * b ≤ 3 ^ m * b := mul_le_mul_of_nonneg_right (h1.trans h3) b0
    rw [pow_succ, pow_succ, pow_succ]
    nlinarith

/-- All lifts of a residue but one are far from zero. -/
theorem far_lifts (t : Fq) : ∃ k₀ : ℤ, ∀ k ≠ k₀, (4000000 : ℝ) ^ 2 ≤ ((q : ℝ) * k + (t.val : ℝ)) ^ 2 := by
  have h : t.val < 8380417 := ZMod.val_lt t
  generalize t.val = r at h
  refine ⟨if r ≤ 4000000 then 0 else -1, fun k hk => ?_⟩
  have e : 4000000 ≤ |8380417 * k + (r : ℤ)| := by
    rw [le_abs]
    split_ifs at hk <;> omega
  have e' : (4000000 : ℝ) ≤ |8380417 * (k : ℝ) + r| := by exact_mod_cast e
  rw [show ((q : ℕ) : ℝ) = 8380417 by norm_num [q], ← sq_abs (_ + _)]
  exact pow_le_pow_left₀ (by norm_num) e' 2

theorem Wq_le : (Wq : ℝ) ≤ 2 := by
  have : Wq ≤ 2 := by decide +kernel
  exact_mod_cast this

theorem th_pow_split {u : ℝ} (hu : 0 < u) (h8 : u ≤ 10 ^ 8) {m : ℕ} (hm : 0 < m) (t : Fq) :
    th u t ^ m ≤ th (u / m) t + exp (-1000) * 2 * 3 ^ m := by
  obtain ⟨k₀, hk⟩ := far_lifts t
  have m0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have u2 : 0 < 2 * u := by positivity
  have h1 : th u t ≤ exp (-((q : ℝ) * k₀ + (t.val : ℝ)) ^ 2 / (2 * u)) + exp (-1000) * th (2 * u) t := by
    refine hasSum_le (fun k => ?_) (summable_th hu t).hasSum ((hasSum_ite_eq k₀ _).add ((summable_th u2 t).hasSum.mul_left _))
    split_ifs with h
    · rw [h]; exact le_add_of_nonneg_right (by positivity)
    · have := hk k h
      generalize ((q : ℝ) * k + (t.val : ℝ)) ^ 2 = x at this
      rw [zero_add, ← exp_add, exp_le_exp]
      have e : -x / (2 * u) = -(x / (4 * u)) + -x / (2 * (2 * u)) := by field_simp; ring
      have : 1000 ≤ x / (4 * u) := by rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
  have h2 : th (2 * u) t ≤ 2 := by
    have := MoulinMajority.Live.Hints.Cert.th_pow_le' u2 (by linarith) (show 1 ≤ 256 by norm_num)
    rw [pow_one] at this
    exact (th_le_th_zero u2 t).trans (this.trans Wq_le)
  have h3 : exp (-1000) * 2 ≤ 1 := by
    have := add_one_le_exp (1000 : ℝ)
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    linarith
  have h4 : exp (-((q : ℝ) * k₀ + (t.val : ℝ)) ^ 2 / (2 * u)) ^ m ≤ th (u / m) t := by
    refine le_trans (le_of_eq ?_) ((summable_th (div_pos hu m0) t).le_tsum k₀ fun _ _ => (exp_pos _).le)
    rw [← exp_nat_mul]
    congr 1
    field_simp
  have h5 : exp (-((q : ℝ) * k₀ + (t.val : ℝ)) ^ 2 / (2 * u)) ≤ 1 :=
    exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) u2.le)
  refine (pow_le_pow_left₀ (th_nonneg _ _) (h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (exp_pos _).le))) m).trans ?_
  exact (add_pow_le_three (exp_pos _).le h5 (by positivity) h3 m).trans (add_le_add h4 le_rfl)

theorem eps_half {x : ℝ} (hx : 1 / 2 ≤ x) : eps x ≤ 1 / 1000 := by
  refine (eps_le (by linarith)).trans ?_
  have hπ : 3.14 < π := Real.pi_gt_d2
  have he : (2.7 : ℝ) < exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h : exp (-(2 * π ^ 2 * x)) ≤ 1 / 4000 := by
    calc _ ≤ exp (-(9 : ℕ)) := exp_le_exp.2 (by push_cast; nlinarith)
      _ = 1 / exp 1 ^ 9 := by rw [← exp_nat_mul, exp_neg, mul_one, one_div]
      _ ≤ 1 / (2.7 : ℝ) ^ 9 := by gcongr
      _ ≤ 1 / 4000 := by norm_num
  rw [div_le_iff₀ (by linarith)]
  linarith

set_option exponentiation.threshold 1100 in
theorem tiny {m : ℕ} (hm : m ≤ 256) : (q : ℝ) * (exp (-1000) * 2 * 3 ^ m) ≤ 1 / 1000 := by
  have he : (2 : ℝ) ≤ exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  have h : exp (-1000) ≤ 1 / 2 ^ 1000 := by
    calc _ = 1 / exp 1 ^ 1000 := by rw [← exp_nat_mul, exp_neg, mul_one, one_div, Nat.cast_ofNat]
      _ ≤ 1 / (2 : ℝ) ^ 1000 := by gcongr
  have h3 : (3 : ℝ) ^ m ≤ 3 ^ 256 := pow_le_pow_right₀ (by norm_num) hm
  calc _ ≤ (q : ℝ) * (1 / 2 ^ 1000 * 2 * 3 ^ 256) := by gcongr
    _ ≤ _ := by norm_num [q]

theorem sum_add_const {F : Type} [Fintype F] (f : F → ℝ) (a : ℝ) : ∑ t, (f t + a) = ∑ t, f t + Fintype.card F * a := by
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]

/-- The `m`-th powers sum to about `√(2π u/m)`. -/
theorem sum_th_pow {u P : ℝ} {m : ℕ} (h8 : u ≤ 10 ^ 8) (hm : 0 < m) (hm' : m ≤ 256) (hx : 1 / 2 ≤ u / m) (P0 : 0 ≤ P)
    (hP : 2 * 3.141593 * (u / m) ≤ P ^ 2) : ∑ t, th u t ^ m ≤ P * (1 + 1 / 1000) + 1 / 1000 := by
  have x0 : 0 < u / m := by linarith
  have hu : 0 < u := (div_pos_iff_of_pos_right (Nat.cast_pos.2 hm)).1 x0
  have hπ : π < 3.141593 := Real.pi_lt_d6
  refine (sum_le_sum fun t _ => th_pow_split hu h8 hm t).trans ?_
  rw [sum_add_const, sum_th x0, card_Fq]
  refine add_le_add ((theta_le x0 0).trans ?_) (tiny hm')
  exact mul_le_mul (sqrt_le_iff.2 ⟨P0, by nlinarith⟩) (by linarith [eps_half hx]) (by linarith [eps_nonneg (u / m)]) P0

end Glaze.Game.Signing.Dropped
