import Rime.Proof.Lemmas.Hints.RoundD
/-! # Poisson summation for Gaussians with a phase -/

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Hints

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def ee (x : ℝ) : ℂ := Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_sum (x : ι → ℝ) : ee (∑ i, x i) = ∏ i, ee (x i) := by
  unfold ee; rw [← Complex.exp_sum]; congr 1; push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

lemma ee_int_mul (n : ℤ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  unfold ee; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring

lemma ee_eq_one_iff (x : ℝ) : ee x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, ?_⟩
    have h2 : (((2 * π * x : ℝ) : ℂ)) = ((2 * π * n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [h]; push_cast; ring
    exact mul_left_cancel₀ hp (Complex.ofReal_injective h2)
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

lemma ee_int (n : ℤ) : ee n = 1 := (ee_eq_one_iff _).2 ⟨n, rfl⟩

noncomputable def gh (s y : ℝ) : ℝ := rexp (-2 * π ^ 2 * s ^ 2 * y ^ 2)

lemma gh_pos (s y : ℝ) : 0 < gh s y := Real.exp_pos _

lemma summable_rho' {s : ℝ} (hs : 0 < s) (u : ℝ) : Summable fun j : ℤ => rho s ((j : ℝ) - u) := by
  by_contra h
  have := theta_pos hs u
  unfold theta at this
  rw [tsum_eq_zero_of_not_summable h] at this
  exact lt_irrefl _ this

lemma summable_gh {s : ℝ} (hs : 0 < s) (ξ : ℝ) : Summable fun n : ℤ => gh s ((n : ℝ) + ξ) := by
  have ht : 0 < 1 / (2 * π * s) := by positivity
  refine (summable_rho' ht (-ξ)).congr fun n => ?_
  unfold rho gh
  congr 1
  have := Real.pi_pos
  field_simp
  ring

lemma poisson1 {s : ℝ} (hs : 0 < s) (u ξ : ℝ) :
    ∑' j : ℤ, (phi1 s ((j : ℝ) - u) : ℂ) * ee (j * ξ) =
      ∑' n : ℤ, (gh s ((n : ℝ) + ξ) : ℂ) * ee (u * ((n : ℝ) + ξ)) := by
  have ha : 0 < 2 * π * s ^ 2 := by positivity
  have h := Complex.tsum_exp_neg_quadratic (a := ((2 * π * s ^ 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact ha) (Complex.I * u - ((2 * π * s ^ 2 * ξ : ℝ) : ℂ))
  have hsq : ((2 * π * s ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((s * √(2 * π) : ℝ) : ℂ) := by
    have : (2 * π * s ^ 2) ^ (1 / 2 : ℝ) = s * √(2 * π) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]; ring
    rw [← this, Complex.ofReal_cpow ha.le]; norm_num
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set c : ℂ := Complex.exp (-(2 * π ^ 2 * s ^ 2 * ξ ^ 2) + 2 * π * u * ξ * Complex.I) with hc
  rw [hsq] at h
  have h' := congrArg (fun t => c * t) h
  rw [← tsum_mul_left, ← mul_assoc, ← tsum_mul_left] at h'
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc _ = _ := tsum_congr fun j => ?_
    _ = _ := h'.symm
    _ = _ := tsum_congr fun n => ?_
  · unfold phi1 rho ee
    rw [Complex.ofReal_div, Complex.ofReal_exp, hc, mul_right_comm (Complex.exp _),
      ← Complex.exp_add, div_mul_eq_mul_div, ← Complex.exp_add, mul_one_div]
    congr 2
    push_cast
    field_simp
    ring_nf
    rw [hI]
    have h4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
    have h3 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    simp only [h4, h3]
    ring
  · unfold gh ee
    rw [Complex.ofReal_exp, hc, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

lemma pi_count : (Measure.pi fun _ : ι => (Measure.count : Measure ℤ)) = Measure.count := by
  refine Measure.ext_of_singleton fun z => ?_
  simp [Measure.pi_singleton]

lemma tsum_pi_prod (f : ι → ℤ → ℂ) (hf : ∀ i, Summable fun j => ‖f i j‖) :
    (Summable fun z : ι → ℤ => ‖∏ i, f i (z i)‖) ∧
      ∑' z : ι → ℤ, ∏ i, f i (z i) = ∏ i, ∑' j, f i j := by
  have hi : ∀ i, Integrable (f i) Measure.count := fun i => integrable_count_iff.2 (hf i)
  have hp : Integrable (fun z : ι → ℤ => ∏ i, f i (z i)) Measure.count := by
    rw [← pi_count]; exact Integrable.fintype_prod hi
  refine ⟨integrable_count_iff.1 hp, ?_⟩
  have h := integral_fintype_prod_eq_prod (μ := fun _ : ι => (Measure.count : Measure ℤ)) f
  rw [pi_count, integral_countable hp] at h
  simp only [integral_countable (hi _)] at h
  simpa [measureReal_def] using h

/-- The Fourier transform at ξ of the Gaussian density with the deviations s. -/
noncomputable def ghat (s ξ : ι → ℝ) : ℝ := rexp (-2 * π ^ 2 * ∑ i, s i ^ 2 * ξ i ^ 2)

lemma ghat_eq (s ξ : ι → ℝ) : ghat s ξ = ∏ i, gh (s i) (ξ i) := by
  unfold ghat gh
  rw [← Real.exp_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma ghat_pos (s ξ : ι → ℝ) : 0 < ghat s ξ := Real.exp_pos _

@[simp] lemma ghat_zero (s : ι → ℝ) : ghat s 0 = 1 := by simp [ghat]

lemma summable_phi {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) :
    Summable fun z : ι → ℤ => phi s (fun i => z i - u i) := by
  have h := (tsum_pi_prod (fun i j => (phi1 (s i) ((j : ℝ) - u i) : ℂ)) fun i => by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (phi1_pos (hs i) _)]
    exact (summable_rho' (hs i) (u i)).div_const _).1
  refine h.congr fun z => ?_
  rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_pos (phi_pos hs _)

lemma summable_ghat {s : ι → ℝ} (hs : ∀ i, 0 < s i) (ξ : ι → ℝ) :
    Summable fun k : ι → ℤ => ghat s (fun i => k i + ξ i) := by
  have h := (tsum_pi_prod (fun i n => (gh (s i) ((n : ℝ) + ξ i) : ℂ)) fun i => by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gh_pos _ _)]
    exact summable_gh (hs i) (ξ i)).1
  refine h.congr fun k => ?_
  rw [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs, ← ghat_eq s fun i => k i + ξ i]
  exact abs_of_pos (ghat_pos _ _)

theorem poisson_pi {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u ξ : ι → ℝ) :
    ∑' z : ι → ℤ, (phi s (fun i => z i - u i) : ℂ) * ee (∑ i, z i * ξ i) =
      ∑' k : ι → ℤ, (ghat s (fun i => k i + ξ i) : ℂ) * ee (∑ i, u i * (k i + ξ i)) := by
  have h1 := (tsum_pi_prod (fun i j => (phi1 (s i) ((j : ℝ) - u i) : ℂ) * ee (j * ξ i)) fun i => by
    simp only [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (phi1_pos (hs i) _)]
    exact (summable_rho' (hs i) (u i)).div_const _).2
  have h2 := (tsum_pi_prod
    (fun i n => (gh (s i) ((n : ℝ) + ξ i) : ℂ) * ee (u i * ((n : ℝ) + ξ i))) fun i => by
    simp only [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (gh_pos _ _)]
    exact summable_gh (hs i) (ξ i)).2
  simp only [poisson1 (hs _)] at h1
  rw [← h2] at h1
  simp only [Finset.prod_mul_distrib] at h1
  simp only [ee_sum, ghat_eq, phi, Complex.ofReal_prod]
  exact h1

end Rime.Lemmas.Hints
