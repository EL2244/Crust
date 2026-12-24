import Common.Projection.Proof.Defs

/-! # Poisson summation for the periodised Gaussian: Theta(x) = sum_n c_n cos(2 pi n x/Q), with
c_n = sqrt(pi/a)/Q exp(-pi^2 n^2/(a Q^2)), from Mathlib's Complex.tsum_exp_neg_quadratic. -/

open scoped BigOperators Real

namespace Common.Projection

/-- exp(-c n^2) is summable over Z for c > 0. -/
lemma summable_gauss {c : ℝ} (hc : 0 < c) : Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hq : Real.exp (-c) < 1 := by
    have := Real.exp_lt_exp.mpr (show -c < 0 by linarith); simpa using this
  have h1 : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have hle : ∀ n : ℕ, Real.exp (-c * ((n : ℤ) : ℝ) ^ 2) ≤ Real.exp (-c) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith
    push_cast; nlinarith
  apply Summable.of_nat_of_neg
  · exact Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hle h1
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) h1
    have := hle n
    simpa [neg_sq] using this

lemma cf_nonneg (a Q : ℝ) (hQ : 0 < Q) (n : ℤ) : 0 ≤ cf a Q n := by
  unfold cf; exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hQ.le) (Real.exp_pos _).le

lemma summable_cf {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) : Summable (cf a Q) := by
  have hc : 0 < π ^ 2 / (a * Q ^ 2) := by positivity
  have := (summable_gauss hc).mul_left (Real.sqrt (π / a) / Q)
  refine this.congr (fun n => ?_)
  unfold cf; congr 2; ring

lemma summable_cf_mul {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (g : ℤ → ℝ) (hg : ∀ n, |g n| ≤ 1) :
    Summable (fun n => cf a Q n * g n) := by
  refine Summable.of_norm_bounded (summable_cf ha hQ) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cf_nonneg a Q hQ n)]
  exact mul_le_of_le_one_right (cf_nonneg a Q hQ n) (hg n)

/-- Hop 1: Jacobi's formula. -/
theorem poisson_holds : Poisson := by
  intro a Q ha hQ x
  have hsum := summable_cf_mul ha hQ (fun n : ℤ => Real.cos (2 * π * n * x / Q)) (fun n => Real.abs_cos_le_one _)
  refine (hsum.hasSum_iff).mpr ?_
  -- the complex identity
  set A : ℂ := ((a * Q ^ 2 / π : ℝ) : ℂ) with hAdef
  set B : ℂ := ((-(a * Q * x) / π : ℝ) : ℂ) with hBdef
  have hAre : 0 < A.re := by rw [hAdef, Complex.ofReal_re]; positivity
  have key := Complex.tsum_exp_neg_quadratic hAre B
  have hL : ∀ k : ℤ, Complex.exp (-π * A * (k : ℂ) ^ 2 + 2 * π * B * k) =
      ((Real.exp (a * x ^ 2) * Real.exp (-a * (x + k * Q) ^ 2) : ℝ) : ℂ) := by
    intro k
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [hAdef, hBdef]; push_cast
    field_simp
    ring
  have hR : ∀ n : ℤ, Complex.exp (-π / A * ((n : ℂ) + Complex.I * B) ^ 2) =
      ((Real.exp (a * x ^ 2) * Real.exp (-(π ^ 2 * (n : ℝ) ^ 2) / (a * Q ^ 2)) : ℝ) : ℂ) *
        Complex.exp (2 * π * Complex.I * n * x / Q) := by
    intro n
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [hAdef, hBdef]; push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [hL, hR] at key
  set E := Real.exp (a * x ^ 2) with hE
  set g : ℤ → ℝ := fun n => Real.exp (-(π ^ 2 * (n : ℝ) ^ 2) / (a * Q ^ 2)) with hg
  have hgs : Summable g := by
    have hc : 0 < π ^ 2 / (a * Q ^ 2) := by positivity
    refine (summable_gauss hc).congr (fun n => ?_)
    simp only [hg]; congr 1; ring
  have hS : Summable (fun n : ℤ => ((E * g n : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * x / Q)) := by
    refine Summable.of_norm ((hgs.mul_left E).congr (fun n => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : 2 * π * Complex.I * n * x / Q = ((2 * π * n * x / Q : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre := congrArg Complex.re key
  rw [← Complex.ofReal_tsum, Complex.ofReal_re] at hre
  have hα : 0 ≤ a * Q ^ 2 / π := by positivity
  have hApow : A ^ (1 / 2 : ℂ) = (((a * Q ^ 2 / π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [hAdef, Complex.ofReal_cpow hα]; push_cast; rfl
  rw [hApow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.re_tsum hS] at hre
  have hterm : ∀ n : ℤ, (((E * g n : ℝ) : ℂ) * Complex.exp (2 * π * Complex.I * n * x / Q)).re =
      E * (g n * Real.cos (2 * π * n * x / Q)) := by
    intro n
    have : 2 * π * Complex.I * n * x / Q = ((2 * π * n * x / Q : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
  simp_rw [hterm] at hre
  rw [tsum_mul_left, tsum_mul_left] at hre
  have hEpos : 0 < E := Real.exp_pos _
  have hsq : Real.sqrt (π / a) / Q * (a * Q ^ 2 / π) ^ (1 / 2 : ℝ) = 1 := by
    rw [Real.sqrt_eq_rpow, div_mul_eq_mul_div, ← Real.mul_rpow (by positivity) hα]
    have : π / a * (a * Q ^ 2 / π) = Q ^ 2 := by field_simp
    rw [this, ← Real.sqrt_eq_rpow, Real.sqrt_sq hQ.le, div_self hQ.ne']
  have hth : theta a Q x = 1 / (a * Q ^ 2 / π) ^ (1 / 2 : ℝ) * ∑' n, g n * Real.cos (2 * π * n * x / Q) := by
    unfold theta
    apply mul_left_cancel₀ hEpos.ne'
    rw [hre]; ring
  rw [hth, ← tsum_mul_left]
  congr 1; funext n
  unfold cf
  have hne : (a * Q ^ 2 / π) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
  have hc : Real.sqrt (π / a) / Q = 1 / (a * Q ^ 2 / π) ^ (1 / 2 : ℝ) := by
    rw [eq_div_iff hne]; exact hsq
  rw [hc]; simp only [hg]; ring

end Common.Projection
