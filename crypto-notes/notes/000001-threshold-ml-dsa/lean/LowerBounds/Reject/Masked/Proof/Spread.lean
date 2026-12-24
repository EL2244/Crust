import LowerBounds.Reject.Masked.Proof.Defs
import LowerBounds.Reject.Masked.Proof.Laplace
/-! # The length of a linear image stays near its root mean square

Above the root mean square the length lies under its tangents in the squared length, and below it the gap is at most the
gap of the squares over the root. Both are affine in the squared length, whose transform is known. A normal variable
turns the square in the exponent into a linear term. -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Spread

theorem cosh_le (x : ℝ) : cosh (max x 0) ≤ exp x - x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, cosh_zero]; linarith [add_one_le_exp x]
  · rw [max_eq_left h, ← cosh_add_sinh]; linarith [self_le_sinh_iff.2 h]

/-- The square in the exponent, as a mean over a normal variable. -/
theorem exp_sq_eq {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    ENNReal.ofReal (exp (a * u ^ 2)) = ∫⁻ y, ENNReal.ofReal (cosh (√(2 * a) * |y| * u)) ∂gaussianReal 0 1 := by
  have e : ∀ y : ℝ, cosh (√(2 * a) * |y| * u) = (exp (√(2 * a) * u * y) + exp (-(√(2 * a) * u) * y)) / 2 := fun y => by
    rw [← cosh_abs, abs_mul, abs_mul, abs_abs, ← abs_mul, ← abs_mul, cosh_abs, cosh_eq]
    congr 2 <;> ring_nf
  have hm : ∀ t : ℝ, ∫ y, exp (t * y) ∂gaussianReal 0 1 = exp (t ^ 2 / 2) := fun t => by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have hi := fun t : ℝ => integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  have hi2 : Integrable (fun y => (exp (√(2 * a) * u * y) + exp (-(√(2 * a) * u) * y)) / 2) (gaussianReal 0 1) :=
    ((hi _).add (hi _)).div_const 2
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hi2 (ae_of_all _ fun y => by positivity),
    integral_div, integral_add (hi _) (hi _), hm, hm, neg_sq, mul_pow, sq_sqrt (by positivity)]
  congr 1
  rw [show 2 * a * u ^ 2 / 2 = a * u ^ 2 by ring]; ring

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]

theorem square_le {u : Z → ℝ} (hu : Measurable u) {a k : ℝ} (ha : 0 ≤ a) (h1 : 4 * a * k < 1)
    (h : ∀ t, 0 ≤ t → ∫⁻ z, ENNReal.ofReal (cosh (t * u z)) ∂μ ≤ ENNReal.ofReal (exp (k * t ^ 2))) :
    ∫⁻ z, ENNReal.ofReal (exp (a * u z ^ 2)) ∂μ ≤ ENNReal.ofReal (1 / √(1 - 4 * a * k)) := by
  simp_rw [exp_sq_eq ha]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))]
  refine (lintegral_mono fun y => h _ (by positivity)).trans (le_of_eq ?_)
  have hp : 0 < 1 + 2 * -(2 * a * k) := by linarith
  have e := Gauss.laplace_one' hp
  have e' : ∀ y : ℝ, exp (k * (√(2 * a) * |y|) ^ 2) = exp (-(-(2 * a * k) * y ^ 2)) := fun y => by
    rw [mul_pow, sq_sqrt (by positivity), sq_abs]; congr 1; ring
  simp_rw [e']
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (e ▸ (rpow_pos_of_pos hp _).ne'))
    (ae_of_all _ fun y => (exp_pos _).le), e, rpow_neg hp.le, ← sqrt_eq_rpow, one_div]
  congr 3; ring

omit [IsProbabilityMeasure μ] in
theorem cosh_mean_le {u w : Z → ℝ} {t c : ℝ} (ht : 0 ≤ t) (huw : ∀ z, t * u z ≤ w z) (hw : Integrable w μ)
    (h0 : 0 ≤ ∫ z, w z ∂μ) (he : Integrable (fun z => exp (w z)) μ) (hc : ∫ z, exp (w z) ∂μ ≤ c) :
    ∫⁻ z, ENNReal.ofReal (cosh (t * max (u z) 0)) ∂μ ≤ ENNReal.ofReal c := by
  refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (q := exp (w z) - w z) ?_).trans ?_
  · refine le_trans (cosh_le_cosh.2 ?_) (cosh_le _)
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (le_max_right _ _), mul_max_of_nonneg _ _ ht, mul_zero]
    exact max_le_max_right _ (huw z)
  have hi : Integrable (fun z => exp (w z) - w z) μ := he.sub hw
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun z => by simp only [Pi.zero_apply]; linarith [add_one_le_exp (w z)]), integral_sub he hw]
  exact ENNReal.ofReal_le_ofReal (by linarith)

variable {α β : Type} [Fintype α] [Fintype β] (B : Euc β →L[ℝ] Euc α) {l m t : ℝ}

theorem upper (hl : ∀ z, ‖B z‖ ^ 2 ≤ l * ‖z‖ ^ 2) (hl0 : 0 ≤ l) (hf : frob B = m ^ 2) (hm : 0 < m) (ht : 0 ≤ t) :
    ∫⁻ z, ENNReal.ofReal (cosh (t * max (‖B z‖ - m) 0)) ∂normal β ≤ ENNReal.ofReal (exp (l / 2 * t ^ 2)) := by
  have hm' : 0 < m + t * l := by positivity
  have hs : 2 * (t / (2 * (m + t * l))) * l = t * l / (m + t * l) := by field_simp
  obtain ⟨hi, he⟩ := Laplace.growth_le B hl (t := t / (2 * (m + t * l))) (by positivity)
    (by rw [hs, div_lt_one hm']; linarith)
  obtain ⟨hq, eq⟩ := Laplace.mean_sq B
  refine cosh_mean_le _ (w := fun z => t / (2 * (m + t * l)) * ‖B z‖ ^ 2 + t * ((m + t * l) / 2 - m)) ht (fun z => ?_)
    ((hq.const_mul _).add (integrable_const _)) ?_ ?_ ?_
  · have : t / (2 * (m + t * l)) * ‖B z‖ ^ 2 + t * ((m + t * l) / 2 - m) - t * (‖B z‖ - m) =
        t / (2 * (m + t * l)) * (‖B z‖ - (m + t * l)) ^ 2 := by field_simp; ring
    have h0 : 0 ≤ t / (2 * (m + t * l)) * (‖B z‖ - (m + t * l)) ^ 2 := by positivity
    linarith
  · rw [integral_add (hq.const_mul _) (integrable_const _), integral_const_mul, eq, hf, integral_const, probReal_univ,
      one_smul, show t / (2 * (m + t * l)) * m ^ 2 + t * ((m + t * l) / 2 - m) = t / (2 * (m + t * l)) * (t * l) ^ 2 by
        field_simp; ring]
    positivity
  · simp_rw [exp_add]; exact hi.mul_const _
  · simp_rw [exp_add]
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans (le_of_eq ?_)
    rw [← exp_add, hs, hf, show 1 - t * l / (m + t * l) = m / (m + t * l) by field_simp; ring]
    congr 1; field_simp; ring

theorem lower (hl : ∀ z, ‖B z‖ ^ 2 ≤ l * ‖z‖ ^ 2) (hf : frob B = m ^ 2) (hm : 0 < m) (ht : 0 ≤ t) :
    ∫⁻ z, ENNReal.ofReal (cosh (t * max ((m ^ 2 - ‖B z‖ ^ 2) / m) 0)) ∂normal β ≤ ENNReal.ofReal (exp (l * t ^ 2)) := by
  have hi := Laplace.integrable_decay B (t := t / m) (by positivity)
  have he := Laplace.decay_le_exp B hl (t := t / m) (by positivity)
  obtain ⟨hq, eq⟩ := Laplace.mean_sq B
  refine cosh_mean_le _ (w := fun z => -(t / m * ‖B z‖ ^ 2) + t * m) ht (fun z => le_of_eq (by field_simp; ring))
    ((hq.const_mul _).neg.add (integrable_const _)) ?_ ?_ ?_
  · have hn : Integrable (fun z => -(t / m * ‖B z‖ ^ 2)) (normal β) := (hq.const_mul _).neg
    rw [integral_add hn (integrable_const _), integral_neg, integral_const_mul, eq, hf, integral_const,
      probReal_univ, one_smul]
    exact le_of_eq (by field_simp; ring)
  · simp_rw [exp_add]; exact hi.mul_const _
  · simp_rw [exp_add]
    rw [integral_mul_const]
    refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans (le_of_eq ?_)
    rw [← exp_add, hf]
    congr 1; field_simp; ring

theorem point {a N m : ℝ} (ha : 0 ≤ a) (hN : 0 ≤ N) (hm : 0 < m) :
    exp (a * (N - m) ^ 2) + 1 ≤ exp (a * max (N - m) 0 ^ 2) + exp (a * max ((m ^ 2 - N ^ 2) / m) 0 ^ 2) := by
  rcases le_total m N with h | h
  · rw [max_eq_left (sub_nonneg.2 h)]
    exact add_le_add_right (one_le_exp (by positivity)) _
  · have h1 : m - N ≤ (m ^ 2 - N ^ 2) / m := by rw [le_div_iff₀ hm]; nlinarith
    rw [max_eq_right (sub_nonpos.2 h), max_eq_left ((sub_nonneg.2 h).trans h1), add_comm, show (N - m) ^ 2 = (m - N) ^ 2 by ring]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
    gcongr

end Spread

theorem spread_holds : Spread := by
  intro α β _ _ B l m a hl hf hm ha h1
  have hl0 : 0 ≤ l := by
    obtain ⟨e, he, hs, -⟩ := Laplace.exists_weights B hl
    obtain ⟨i, -⟩ := Finset.nonempty_of_sum_ne_zero (hs.trans_ne (hf ▸ (pow_pos hm 2).ne'))
    exact (he i).1.trans (he i).2
  have hal : 0 ≤ a * l := mul_nonneg ha hl0
  have hU := Spread.square_le (normal β) (u := fun z => max (‖B z‖ - m) 0) (by fun_prop) ha (k := l / 2) (by linarith)
    fun t ht => Spread.upper B hl hl0 hf hm ht
  have hV := Spread.square_le (normal β) (u := fun z => max ((m ^ 2 - ‖B z‖ ^ 2) / m) 0) (by fun_prop) ha h1
    fun t ht => Spread.lower B hl hf hm ht
  rw [show 4 * a * (l / 2) = 2 * a * l by ring] at hU
  rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.le_sub_of_add_le_right ENNReal.one_ne_top (le_trans ?_ (add_le_add hU hV))
  rw [← lintegral_add_left (by fun_prop), ← (lintegral_one.trans measure_univ : ∫⁻ _, 1 ∂normal β = 1),
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (exp_pos _).le zero_le_one,
    ← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (Spread.point ha (norm_nonneg _) hm)

end LowerBounds.Reject.Masked
