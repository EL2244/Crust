import LowerBounds.Reject.Gauss.Proof.Laplace
/-! # The mean of one over the shift's variance

Seen from a response `z`, the shift has variance `Q(z) = Σ_r c_r ‖Cᵀ z_r‖²`. We write `1 / Q` as the integral of
`exp(-t Q)` over `t > 0`, take the mean over `z` polynomial by polynomial, and split the integral by Hölder's
inequality with the weights `w`. The result is a product of powers, so it is linear in logarithms. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal NNReal

variable {R n : ℕ}

/-- The form `Q`. -/
def form (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) (z : Vec R n) : ℝ := ∑ r, c r * seen C fun a => z (r, a)

theorem measurable_form (C : Matrix (Fin n) (Fin n) ℝ) (c : Fin R → ℝ) : Measurable (form C c) := by
  unfold form seen; fun_prop

theorem form_nonneg (C : Matrix (Fin n) (Fin n) ℝ) {c : Fin R → ℝ} (hc : ∀ r, 0 ≤ c r) (z : Vec R n) :
    0 ≤ form C c z := Finset.sum_nonneg fun r _ => mul_nonneg (hc r) (seen_nonneg _ _)

theorem laplace_form (C : Matrix (Fin n) (Fin n) ℝ) {τ t : ℝ} (v : Fin R → ℝ≥0) {c : Fin R → ℝ}
    (hc : ∀ r, 0 ≤ c r) (hτ : 0 < τ) (ht : 0 ≤ t) (h1 : n * τ ≤ ∑ a, ∑ b, C a b ^ 2)
    (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) :
    ∫ z, exp (-(form C c z * t)) ∂(Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (v rk.1)) ≤
      ∏ r, (1 + 2 * (c r * v r) * τ ^ 2 * t) ^ (-(n / (2 * τ)) : ℝ) := by
  have hc' := Measure.infinitePi_map_curry (fun (r : Fin R) (_ : Fin n) => gaussianReal 0 (v r))
  simp only [Measure.infinitePi_eq_pi] at hc'
  have : ∫ z, exp (-(form C c z * t)) ∂(Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (v rk.1)) =
      ∫ y, ∏ r, exp (-(t * c r * seen C (y r)))
        ∂(Measure.pi fun r : Fin R => Measure.pi fun _ : Fin n => gaussianReal 0 (v r)) := by
    rw [← hc', integral_map_equiv]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [form, ← exp_sum, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 2; exact Finset.sum_congr rfl fun r _ => by rw [mul_comm, ← mul_assoc]; rfl
  rw [this, integral_fintype_prod_eq_prod (fun r (y : Fin n → ℝ) => exp (-(t * c r * seen C y)))]
  refine Finset.prod_le_prod₀ (fun r _ => integral_nonneg fun w => (exp_pos _).le) fun r _ => ?_
  refine (laplace_block C (v r) hτ (mul_nonneg ht (hc r)) h1 h2).trans (le_of_eq ?_)
  congr 1; ring

theorem inv_le_laplace {q : ℝ} (hq : 0 ≤ q) :
    (ENNReal.ofReal q)⁻¹ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(q * t))) := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have hi : IntegrableOn (fun t : ℝ => exp (-q * t)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hq
  simp_rw [← neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => (exp_pos _).le),
    integral_exp_mul_Ioi (neg_lt_zero.2 hq), ← ENNReal.ofReal_inv_of_pos hq]
  simp

theorem lintegral_one_add_rpow {A p : ℝ} (hA : 0 < A) (hp : 1 < p) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + A * t) ^ (-p)) = ENNReal.ofReal (1 / (A * (p - 1))) := by
  have hp' : 0 < p - 1 := sub_pos.2 hp
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -(1 / (A * (p - 1))) * (1 + A * t) ^ (-(p - 1)))
      ((1 + A * t) ^ (-p)) t := fun t ht => by
    have ht0 : 0 ≤ t := ht
    have h1 : HasDerivAt (fun t => 1 + A * t) A t := by
      simpa using ((hasDerivAt_id t).const_mul A).const_add 1
    refine HasDerivAt.congr_deriv ((h1.rpow_const (p := -(p - 1)) (Or.inl (by positivity))).const_mul _) ?_
    rw [show -(p - 1) - 1 = -p by ring]; field_simp
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (1 + A * t) ^ (-p) := fun t ht => by
    have ht0 : 0 < t := ht
    positivity
  have ht : Tendsto (fun t => -(1 / (A * (p - 1))) * (1 + A * t) ^ (-(p - 1))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hp').comp
      (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hA))).const_mul (-(1 / (A * (p - 1))))
    rw [mul_zero] at this; exact this
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd hpos ht)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hpos)), integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht]
  simp

/-- The mean of `1 / Q` is at most a product of powers of the polynomials' variances. -/
theorem inverse_form (C : Matrix (Fin n) (Fin n) ℝ) {τ : ℝ} (v : Fin R → ℝ≥0) {c w : Fin R → ℝ}
    (hc : ∀ r, 0 ≤ c r) (hτ : 0 < τ) (h1 : n * τ ≤ ∑ a, ∑ b, C a b ^ 2)
    (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) (hw : Weights n τ w)
    (hpos : ∀ r, 0 < w r → 0 < c r * v r) :
    ∫⁻ z, (ENNReal.ofReal (form C c z))⁻¹ ∂(Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (v rk.1)) ≤
      ENNReal.ofReal (∏ r, (w r / (c r * v r * τ * (n - 2 * τ * w r))) ^ w r) := by
  set μ := Measure.pi fun rk : Fin R × Fin n => gaussianReal 0 (v rk.1)
  have hm := measurable_form C c
  have hθ : ∀ r, 0 ≤ c r * v r := fun r => mul_nonneg (hc r) (v r).coe_nonneg
  let f : Fin R → ℝ → ℝ≥0∞ := fun r t => ENNReal.ofReal ((1 + 2 * (c r * v r) * τ ^ 2 * t) ^ (-(n / (2 * τ) / w r)))
  calc ∫⁻ z, (ENNReal.ofReal (form C c z))⁻¹ ∂μ
      ≤ ∫⁻ z, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (exp (-(form C c z * t))) ∂volume ∂μ :=
        lintegral_mono fun z => inv_le_laplace (form_nonneg C hc z)
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (exp (-(form C c z * t))) ∂μ :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∏ r, f r t ^ w r := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        have hi : Integrable (fun z => exp (-(form C c z * t))) μ :=
          (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
            exact mul_nonneg (form_nonneg C hc z) ht0.le)
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun z => (exp_pos _).le)]
        refine (ENNReal.ofReal_le_ofReal (laplace_form C v hc hτ ht0.le h1 h2)).trans ?_
        have hb : ∀ r, 1 ≤ 1 + 2 * (c r * v r) * τ ^ 2 * t := fun r =>
          le_add_of_nonneg_right (by have := hθ r; positivity)
        rw [ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (zero_le_one.trans (hb r)) _]
        refine Finset.prod_le_prod' fun r _ => ?_
        rcases (hw.1 r).eq_or_lt with h0 | h0
        · rw [← h0, ENNReal.rpow_zero, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (rpow_le_one_of_one_le_of_nonpos (hb r) (neg_nonpos.2 (by positivity)))
        · simp only [f]
          rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (zero_le_one.trans (hb r)) _) h0.le,
            ← rpow_mul (zero_le_one.trans (hb r)), neg_mul, div_mul_cancel₀ _ h0.ne']
    _ ≤ ∏ r, (∫⁻ t in Ioi (0 : ℝ), f r t) ^ w r :=
        ENNReal.lintegral_prod_norm_pow_le _ (fun r _ => Measurable.aemeasurable (by simp only [f]; fun_prop))
          hw.2.1 fun r _ => hw.1 r
    _ = _ := by
        have hn : ∀ r, 0 < n - 2 * τ * w r := fun r => sub_pos.2 (hw.2.2 r)
        have hq : ∀ r, 0 ≤ w r / (c r * v r * τ * (n - 2 * τ * w r)) := fun r => by
          have := hθ r; have := hn r; have := hw.1 r; positivity
        rw [ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (hq r) _]
        refine Finset.prod_congr rfl fun r _ => ?_
        rcases (hw.1 r).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        · have hθ' := hpos r h0
          have hn' := hn r
          have hp : 1 < n / (2 * τ) / w r := by
            rw [div_div, one_lt_div (by positivity)]; exact hw.2.2 r
          simp only [f]
          rw [lintegral_one_add_rpow (by positivity) hp, ← ENNReal.ofReal_rpow_of_nonneg (hq r) h0.le]
          congr 2
          rw [show (n : ℝ) / (2 * τ) / w r - 1 = (n - 2 * τ * w r) / (2 * τ * w r) by field_simp]
          field_simp

end LowerBounds.Reject.Gauss
