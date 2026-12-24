import Common.Tools.GaussMass
/-! # One coordinate: the first harmonic of the Gaussian sum, and the mean square over residue classes -/
noncomputable section
namespace PackedResponses.Proof
open Real Finset Common Common.Gauss
open scoped ENNReal

/-- The size of the first harmonic. -/
def bee (a : ℝ) : ℝ := exp (-2 * π ^ 2 * a ^ 2)
theorem bee_pos (a : ℝ) : 0 < bee a := exp_pos _
theorem bee_anti {a s : ℝ} (ha : 0 ≤ a) (h : a ≤ s) : bee s ≤ bee a := exp_le_exp.2 (by
  have := pow_le_pow_left₀ ha h 2; nlinarith [sq_nonneg π])

theorem theta_first {s : ℝ} (hs : 0 < s) (hb : bee s ≤ 1 / 2) (u : ℝ) :
    |theta s u / (s * √(2 * π)) - 1 - 2 * bee s * cos (2 * π * u)| ≤ 4 * bee s ^ 4 := by
  set F : ℤ → ℂ := fun n => Complex.exp (-π * ((2 * π * s ^ 2 : ℝ) : ℂ) * n ^ 2 + 2 * π * (Complex.I * u) * n) with hF
  have eF (n : ℤ) : F n = (exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) : ℝ) * Complex.exp ((2 * π * u * n : ℝ) * Complex.I) := by
    rw [hF, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hn (n : ℤ) : ‖F n‖ = exp (-2 * π ^ 2 * s ^ 2 * (n : ℝ) ^ 2) := by
    rw [eF, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  have b0 := bee_pos s
  have le (n : ℕ) : exp (-2 * π ^ 2 * s ^ 2 * ((n : ℝ) + 2) ^ 2) ≤ bee s ^ 4 * (1 / 2) ^ n := by
    calc _ ≤ bee s ^ (4 + n) := by
          rw [bee, ← exp_nat_mul]
          refine exp_le_exp.2 ?_
          have : 0 ≤ π ^ 2 * s ^ 2 := by positivity
          have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
          push_cast; nlinarith [mul_nonneg this h2, mul_nonneg this (sq_nonneg (n : ℝ))]
      _ ≤ _ := by rw [pow_add]; gcongr
  have geo : HasSum (fun n : ℕ => bee s ^ 4 * (1 / 2 : ℝ) ^ n) (bee s ^ 4 * 2) := hasSum_geometric_two.mul_left _
  have hg := summable_delta hs
  have s1 : Summable fun n : ℕ => F ((n : ℤ) + 1) := .of_norm (by simpa only [hn, Int.cast_add, Int.cast_natCast, Int.cast_one] using hg)
  have s2 : Summable fun n : ℕ => F (-((n : ℤ) + 1)) :=
    .of_norm (by simpa only [hn, Int.cast_neg, neg_sq, Int.cast_add, Int.cast_natCast, Int.cast_one] using hg)
  have t1 : ‖∑' n : ℕ, F (((n + 1 : ℕ) : ℤ) + 1)‖ ≤ bee s ^ 4 * 2 := tsum_of_norm_bounded geo fun n => by
    rw [hn]; convert le n using 4; push_cast; ring
  have t2 : ‖∑' n : ℕ, F (-(((n + 1 : ℕ) : ℤ) + 1))‖ ≤ bee s ^ 4 * 2 := tsum_of_norm_bounded geo fun n => by
    rw [hn]; convert le n using 3; push_cast; ring
  have one : F 1 + F (-1) = (2 * bee s * cos (2 * π * u) : ℝ) := by
    rw [eF, eF]
    simp only [Int.cast_one, Int.cast_neg, neg_sq, one_pow, mul_one, mul_neg, bee]
    push_cast
    rw [Complex.cos]; ring_nf
  have hc : 0 < s * √(2 * π) := by positivity
  have e : ((theta s u / (s * √(2 * π)) - 1 - 2 * bee s * cos (2 * π * u) : ℝ) : ℂ) =
      ∑' n : ℕ, F (((n + 1 : ℕ) : ℤ) + 1) + ∑' n : ℕ, F (-(((n + 1 : ℕ) : ℤ) + 1)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_div, theta_poisson hs,
      mul_div_cancel_left₀ _ (by exact_mod_cast hc.ne'), ← one, tsum_of_add_one_of_neg_add_one s1 s2, s1.tsum_eq_zero_add,
      s2.tsum_eq_zero_add, show F 0 = 1 by simp [hF]]
    simp only [Nat.cast_zero, zero_add, Complex.ofReal_one]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
  linarith [norm_add_le (∑' n : ℕ, F (((n + 1 : ℕ) : ℤ) + 1)) (∑' n : ℕ, F (-(((n + 1 : ℕ) : ℤ) + 1)))]

theorem sum_cos {p k : ℕ} (h0 : 0 < k) (hk : k < p) (u : ℝ) : ∑ m ∈ range p, cos (2 * π * k * ((u - m) / p)) = 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (h0.trans hk).ne'
  set ζ : ℂ := Complex.exp (-(2 * π * Complex.I) * k / p)
  have ne : ζ ≠ 1 := fun e => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e
    have : (k : ℂ) = -n * p := by
      have := Complex.two_pi_I_ne_zero
      field_simp at hn
      linear_combination -hn
    have : (p : ℤ) ∣ k := ⟨-n, by exact_mod_cast this.trans (mul_comm _ _)⟩
    exact absurd (Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 this)) hk.not_ge
  have pw : ζ ^ p = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]; exact ⟨-k, by push_cast; field_simp⟩
  have e (m : ℕ) : cos (2 * π * k * ((u - m) / p)) = (Complex.exp ((2 * π * k * (u / p) : ℝ) * Complex.I) * ζ ^ m).re := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; field_simp; ring
  rw [sum_congr rfl fun m _ => e m, ← Complex.re_sum, ← mul_sum, geom_sum_eq ne, pw]
  simp

/-- The mean square of the class sums, by the orthogonality of the first harmonic. -/
theorem sum_sq {a : ℝ} (ha : 0 < a) (hb : bee a ≤ 1 / 2) {p : ℕ} (hp : 3 ≤ p) (u : ℝ) :
    ∑ m ∈ range p, (theta a ((u - m) / p) / (a * √(2 * π))) ^ 2 ≤ p * (1 + 2 * bee a ^ 2 + 17 * bee a ^ 4) := by
  set b := bee a
  have b0 : 0 < b := bee_pos a
  have c1 := sum_cos one_pos (by omega : 1 < p) u
  have c2 := sum_cos two_pos (by omega : 2 < p) u
  have step (m : ℕ) : (theta a ((u - m) / p) / (a * √(2 * π))) ^ 2 ≤ 1 + 2 * b ^ 2 + 17 * b ^ 4 +
      (4 * b * cos (2 * π * (1 : ℕ) * ((u - m) / p)) + 2 * b ^ 2 * cos (2 * π * (2 : ℕ) * ((u - m) / p))) := by
    have h := abs_le.1 (theta_first ha hb ((u - m) / p))
    have e : cos (2 * π * (2 : ℕ) * ((u - m) / p)) = 2 * cos (2 * π * ((u - m) / p)) ^ 2 - 1 := by
      rw [← cos_two_mul]; congr 1; push_cast; ring
    rw [e, Nat.cast_one, mul_one]
    set c := cos (2 * π * ((u - m) / p))
    set r := theta a ((u - m) / p) / (a * √(2 * π)) - 1 - 2 * b * c with hr
    have hc : |c| ≤ 1 := abs_cos_le_one _
    rw [show theta a ((u - m) / p) / (a * √(2 * π)) = 1 + 2 * b * c + r by rw [hr]; ring]
    have b4 : b ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ b0.le hb 4).trans (by norm_num)
    have r2 : r ^ 2 ≤ 16 * b ^ 4 * b ^ 4 := by nlinarith [h.1, h.2]
    have cr : b * c * r ≤ 2 * b ^ 4 := by
      have : |b * c * r| ≤ 1 / 2 * 1 * (4 * b ^ 4) := by
        rw [abs_mul, abs_mul, abs_of_pos b0]; gcongr; exact abs_le.2 h
      linarith [le_abs_self (b * c * r)]
    nlinarith [h.2, pow_pos b0 4]
  refine (sum_le_sum fun m _ => step m).trans_eq ?_
  rw [sum_add_distrib, sum_add_distrib (f := fun m : ℕ => 4 * b * _), ← mul_sum, ← mul_sum, c1, c2]
  simp; ring

/-- The weight of the integers with c x = a. -/
def one {κ : Type} [DecidableEq κ] (c : ℤ → κ) (s u : ℝ) (a : κ) : ℝ≥0∞ := ∑' x : ℤ, if c x = a then .ofReal (rho s (x - u)) else 0
theorem one_class {s : ℝ} (hs : 0 < s) (u : ℝ) {p : ℕ} [NeZero p] (m : ZMod p) :
    one (fun x : ℤ => (x : ZMod p)) s u m = .ofReal (theta (s / p) ((u - m.val) / p)) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have inj : Function.Injective fun k : ℤ => (m.val : ℤ) + p * k := fun a b e => by
    simpa [NeZero.ne p] using e
  rw [one, ← inj.tsum_eq fun x hx => ?_, ← tsum_weights (div_ne_zero hs.ne' hp)]
  · refine tsum_congr fun k => ?_
    rw [if_pos (by simp), show Real.exp _ = rho (s / p) (k - (u - m.val) / p) from rfl, ← rho_mul hp]
    congr 2; push_cast; field_simp; ring
  · have e : (x : ZMod p) = m := by by_contra c; exact hx (if_neg c)
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub m.val x p).1 (by simp [e])
    exact ⟨k, by simp only; linarith⟩
theorem one_all {κ : Type} [DecidableEq κ] (a₀ : κ) {s : ℝ} (hs : 0 < s) (u : ℝ) (a : κ) :
    one (fun _ => a₀) s u a = if a₀ = a then .ofReal (theta s u) else 0 := by
  unfold one
  split_ifs
  exacts [tsum_weights hs.ne' u, tsum_zero]
end PackedResponses.Proof
