import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
/-! # A sum of independent bits takes no value often

One coefficient of `∏ (1 + u z)` is a mean over the unit circle, where each factor is damped by the variance of its bit. -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Finset Real
open scoped BigOperators

theorem one_sub_cos {θ : ℝ} (h : |θ| ≤ 1.2) : 0.43 * θ ^ 2 ≤ 1 - cos θ := by
  have hy : |θ / 2| ≤ 0.6 := by rw [abs_div, abs_two]; linarith
  have a := (abs_le.1 (cos_bound (hy.trans (by norm_num)))).2
  have b := one_sub_sq_div_two_le_cos (x := θ / 2)
  have c : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have d : (θ / 2) ^ 2 ≤ 0.36 := by rw [← sq_abs]; nlinarith [abs_nonneg (θ / 2)]
  rw [show |θ / 2| ^ 4 = ((θ / 2) ^ 2) ^ 2 by rw [← pow_mul, ← abs_pow, abs_of_nonneg (by positivity)]] at a
  have e : θ ^ 2 = 4 * (θ / 2) ^ 2 := by ring
  have z := sq_nonneg (θ / 2)
  generalize (θ / 2) ^ 2 = y at *
  have f : y / 2 - y * 0.36 * (5 / 96) ≤ 1 - cos (θ / 2) := by nlinarith
  have g : 1.82 ≤ 1 + cos (θ / 2) := by linarith
  have k : (y / 2 - y * 0.36 * (5 / 96)) * 1.82 ≤ (1 - cos (θ / 2)) * (1 + cos (θ / 2)) :=
    mul_le_mul f g (by norm_num) (by linarith [cos_le_one (θ / 2)])
  rw [c, e]; nlinarith
theorem damped {θ v : ℝ} (h : |θ| ≤ π) (hv : 0 ≤ v) : exp (-(v * (1 - cos θ))) ≤ exp (-(0.43 * v) * θ ^ 2) + exp (-(0.6192 * v)) := by
  rcases le_total |θ| 1.2 with l | l
  · exact le_add_of_le_of_nonneg (exp_le_exp.2 (by nlinarith [one_sub_cos l])) (exp_pos _).le
  · have a := cos_le_cos_of_nonneg_of_le_pi (by norm_num) h l
    have b := one_sub_cos (θ := 1.2) (by rw [abs_of_pos] <;> norm_num)
    rw [cos_abs] at a
    exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.2 (by nlinarith))
theorem tail_small {v : ℝ} (hv : 7 ≤ v) : exp (-(0.6192 * v)) ≤ 0.0385 / √v := by
  have v0 : 0 < v := by linarith
  have e8 : (2980 : ℝ) ≤ exp 8 := by
    rw [show (8 : ℝ) = (8 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 8)
  have e : exp (1.2384 * v) = exp 8 * exp (1.2384 * v - 8) := by rw [← exp_add]; congr 1; ring
  have big : 675 * v ≤ exp (1.2384 * v) := by
    have := add_one_le_exp (1.2384 * v - 8)
    rw [e]; nlinarith [mul_le_mul e8 this (by linarith) (exp_pos _).le]
  rw [le_div_iff₀ (sqrt_pos.2 v0)]
  refine le_of_sq_le_sq₀ ?_
  rw [mul_pow, sq_sqrt v0.le, ← exp_nat_mul, show ((2 : ℕ) : ℝ) * -(0.6192 * v) = -(1.2384 * v) by push_cast; ring, exp_neg,
    inv_mul_le_iff₀ (exp_pos _)]
  nlinarith
where le_of_sq_le_sq₀ {a : ℝ} (h : a ^ 2 ≤ 0.0385 ^ 2) : a ≤ 0.0385 := (abs_le_of_sq_le_sq' h (by norm_num)).2
/-- The mean of the damping over the circle. -/
theorem circle_le {v : ℝ} (hv : 7 ≤ v) : ∫ θ in -π..π, exp (-(v * (1 - cos θ))) ≤ 2 * π * (0.4689 / √v) := by
  have v0 : 0 < v := by linarith
  have s0 := sqrt_pos.2 v0
  have pp : -π ≤ π := by linarith [pi_pos]
  have g := integrable_exp_neg_mul_sq (b := 0.43 * v) (by linarith)
  have h1 : ∫ θ in -π..π, exp (-(0.43 * v) * θ ^ 2) ≤ √(π / (0.43 * v)) := by
    rw [← integral_gaussian, intervalIntegral.integral_of_le pp]
    exact MeasureTheory.setIntegral_le_integral g (.of_forall fun _ => (exp_pos _).le)
  have h2 : √(π / (0.43 * v)) ≤ 2.703 / √v := by
    rw [le_div_iff₀ s0, ← sqrt_mul (by positivity), show π / (0.43 * v) * v = π / 0.43 by field_simp]
    exact sqrt_le_iff.2 ⟨by norm_num, by rw [div_le_iff₀ (by norm_num)]; linarith [pi_lt_d4]⟩
  refine (intervalIntegral.integral_mono_on pp (by apply Continuous.intervalIntegrable; fun_prop)
    (g.intervalIntegrable.add intervalIntegrable_const) fun θ hθ => damped (abs_le.2 hθ) v0.le).trans ?_
  rw [intervalIntegral.integral_add g.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have t := mul_le_mul_of_nonneg_left (tail_small hv) (show 0 ≤ π - -π by linarith)
  have : 2.703 / √v + (π - -π) * (0.0385 / √v) ≤ 2 * π * (0.4689 / √v) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith [pi_gt_d4]) s0.le
  linarith

theorem norm_factor {u : ℝ} (hu : 0 ≤ u) (θ : ℝ) :
    ‖1 + u * Complex.exp (θ * Complex.I)‖ ≤ (1 + u) * exp (-(u / (1 + u) * (1 - u / (1 + u)) * (1 - cos θ))) := by
  have p : 0 < 1 + u := by linarith
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  have e : ‖1 + u * Complex.exp (θ * Complex.I)‖ ^ 2 = (1 + u) ^ 2 * (-(2 * (u / (1 + u) * (1 - u / (1 + u)) * (1 - cos θ))) + 1) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.add_im, Complex.one_im,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    field_simp
    linear_combination u ^ 2 * sin_sq_add_cos_sq θ
  rw [e, mul_pow, ← exp_nat_mul]
  exact mul_le_mul_of_nonneg_left ((add_one_le_exp _).trans_eq (congrArg _ (by push_cast; ring))) (by positivity)
theorem circle_exp (n : ℤ) : ∫ θ in -π..π, Complex.exp (n * Complex.I * θ) = if n = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with h
  · simp [h]; ring
  · rw [integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero), div_eq_zero_iff, sub_eq_zero]
    refine .inl ?_
    rw [← mul_one (Complex.exp (n * Complex.I * (-π : ℝ))), ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
    congr 1; push_cast; ring
/-- **The elementary symmetric sum** of `u` is at most `∏ (1 + u)` times `0.4689 / √v`, if `v ≥ 7` lies under the variance. -/
theorem esymm_le {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (m : ℕ) {v : ℝ} (hv : 7 ≤ v)
    (h : v ≤ ∑ i, u i / (1 + u i) * (1 - u i / (1 + u i))) :
    ∑ S ∈ powersetCard m (univ : Finset ι), ∏ i ∈ S, u i ≤ (∏ i, (1 + u i)) * (0.4689 / √v) := by
  have pp : -π ≤ π := by linarith [pi_pos]
  let F : ℝ → ℂ := fun θ => (∏ i, (1 + u i * Complex.exp (θ * Complex.I))) * Complex.exp (-(m * Complex.I * θ))
  have e (θ : ℝ) : F θ = ∑ S : Finset ι, (∏ i ∈ S, u i : ℝ) * Complex.exp (((#S : ℤ) - m : ℤ) * Complex.I * θ) := by
    simp only [F]
    rw [prod_one_add, powerset_univ, sum_mul]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    push_cast; congr 2; ring
  have i1 : ∫ θ in -π..π, F θ = (2 * π * ∑ S ∈ powersetCard m (univ : Finset ι), ∏ i ∈ S, u i : ℝ) := by
    simp only [e]
    rw [intervalIntegral.integral_finsetSum fun _ _ => by apply Continuous.intervalIntegrable; fun_prop]
    simp only [intervalIntegral.integral_const_mul, circle_exp, sub_eq_zero, Nat.cast_inj, mul_ite, mul_zero]
    rw [← sum_filter, powersetCard_eq_filter, powerset_univ]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have P0 : 0 ≤ ∏ i, (1 + u i) := prod_nonneg fun i _ => by linarith [hu i]
  have b (θ : ℝ) : ‖F θ‖ ≤ (∏ i, (1 + u i)) * exp (-(v * (1 - cos θ))) := by
    have one : ‖Complex.exp (-(m * Complex.I * θ))‖ = 1 := by
      rw [show -(m * Complex.I * θ : ℂ) = (-(m * θ) : ℝ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp only [F, norm_mul, one, mul_one, norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_factor (hu i) θ).trans ?_
    rw [prod_mul_distrib, ← exp_sum, sum_neg_distrib, ← sum_mul]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (by linarith [cos_le_one θ])))) P0
  have n := intervalIntegral.norm_integral_le_integral_norm (f := F) (μ := MeasureTheory.volume) pp
  rw [i1, Complex.norm_real, Real.norm_eq_abs] at n
  have n' := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) pp (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun θ (_ : θ ∈ Set.Icc (-π) π) => b θ
  rw [intervalIntegral.integral_const_mul] at n'
  have := ((le_abs_self _).trans (n.trans n')).trans (mul_le_mul_of_nonneg_left (circle_le hv) P0)
  rw [mul_left_comm] at this
  exact le_of_mul_le_mul_left this (by linarith [pi_pos])
end ExactSeeds.Filter.Proof
