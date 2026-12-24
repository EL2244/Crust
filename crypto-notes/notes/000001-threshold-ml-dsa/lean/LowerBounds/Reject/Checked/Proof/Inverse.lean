import LowerBounds.Reject.Checked.Statement
import LowerBounds.Reject.Gauss.Proof.Inverse
/-! # Inverse moments of the joint shift's variance

Seen from all responses `z`, the joint shift has variance `Q(z) = Σ_j Q_j(z_j)`. We write `Q^(-m)` as an integral of
`t^(m-1) exp(-t Q)`, take the mean over `z` polynomial by polynomial, and split the integral by Hölder's inequality. -/
noncomputable section
namespace LowerBounds.Reject.Checked
open MeasureTheory ProbabilityTheory Real Set Filter Topology LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

theorem beta_le {A : ℝ} (hA : 0 < A) : ∀ (i : ℕ) (p : ℝ), i + 1 < p →
    IntegrableOn (fun t : ℝ => t ^ i * (1 + A * t) ^ (-p)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ i * (1 + A * t) ^ (-p) ≤ i.factorial / (A * (p - (i + 1))) ^ (i + 1)
  | 0, p, hp => by
    have hp1 : 1 < p := by simpa using hp
    have h := lintegral_one_add_rpow hA hp1
    have hpos : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (1 + A * t) ^ (-p) :=
      (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => by positivity)
    have hi : IntegrableOn (fun t : ℝ => (1 + A * t) ^ (-p)) (Ioi 0) :=
      ⟨Measurable.aestronglyMeasurable (by fun_prop), (hasFiniteIntegral_iff_ofReal hpos).2 (h ▸ ENNReal.ofReal_lt_top)⟩
    refine ⟨by simpa using hi, ?_⟩
    have h0 : 0 < p - 1 := sub_pos.2 hp1
    rw [← ofReal_integral_eq_lintegral_ofReal hi hpos,
      ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hpos) (by positivity)] at h
    simpa using h.le
  | i + 1, p, hp => by
    push_cast at hp
    obtain ⟨hi, hb⟩ := beta_le hA i (p - 1) (by linarith)
    have hi0 := Nat.cast_nonneg (α := ℝ) i
    have hp1 : 0 < p - 1 := by linarith
    have hp2 : 0 < p - 1 - (i + 1) := by linarith
    have split : ∀ t : ℝ, 0 ≤ t → (1 + A * t) ^ (-(p - 1)) = (1 + A * t) ^ (-p) * (1 + A * t) := fun t ht => by
      rw [← rpow_add_one (by positivity)]; congr 1; ring
    have hi' : IntegrableOn (fun t : ℝ => t ^ (i + 1) * (1 + A * t) ^ (-p)) (Ioi 0) := by
      refine Integrable.mono' (hi.const_mul (1 / A)) (Measurable.aestronglyMeasurable (by fun_prop))
        ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) => ?_))
      rw [Real.norm_of_nonneg (by positivity), split t ht.le]
      have : 1 / A * (t ^ i * ((1 + A * t) ^ (-p) * (1 + A * t))) =
          t ^ (i + 1) * (1 + A * t) ^ (-p) + 1 / A * (t ^ i * (1 + A * t) ^ (-p)) := by field_simp; ring
      rw [this]; exact le_add_of_nonneg_right (by positivity)
    refine ⟨hi', ?_⟩
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => t ^ (i + 1) * (1 + A * t) ^ (-(p - 1)))
        ((i + 1) * (t ^ i * (1 + A * t) ^ (-(p - 1))) - A * (p - 1) * (t ^ (i + 1) * (1 + A * t) ^ (-p))) t :=
      fun t ht => by
        have ht0 : 0 ≤ t := ht
        have h1 : HasDerivAt (fun t => 1 + A * t) A t := by
          simpa using ((hasDerivAt_id t).const_mul A).const_add 1
        refine HasDerivAt.congr_deriv ((hasDerivAt_pow (i + 1) t).mul
          (h1.rpow_const (p := -(p - 1)) (Or.inl (by positivity)))) ?_
        rw [show -(p - 1) - 1 = -p by ring, Nat.add_sub_cancel]; push_cast; ring
    have ht : Tendsto (fun t => t ^ (i + 1) * (1 + A * t) ^ (-(p - 1))) atTop (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop hp2).comp
        (tendsto_atTop_add_const_left atTop 1 (tendsto_id.const_mul_atTop hA))).const_mul ((1 / A) ^ (i + 1))
      rw [mul_zero] at this
      refine squeeze_zero' ?_ ?_ this
      · filter_upwards [eventually_ge_atTop 0] with t ht using by positivity
      · filter_upwards [eventually_ge_atTop 0] with t ht
        simp only [Function.comp, id]
        rw [show -(p - 1 - (i + 1)) = ((i + 1 : ℕ) : ℝ) + -(p - 1) by push_cast; ring, rpow_add (by positivity),
          rpow_natCast, ← mul_assoc, ← mul_pow]
        gcongr
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hA]; linarith
    have e := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((hi.const_mul _).sub (hi'.const_mul _)) ht
    rw [integral_sub (hi.const_mul _) (hi'.const_mul _), integral_const_mul, integral_const_mul] at e
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul,
      sub_zero] at e
    push_cast [Nat.factorial_succ]
    rw [show p - (i + 1 + 1) = p - 1 - (i + 1) by ring, pow_succ _ (i + 1), ← div_div, le_div_iff₀ (by positivity),
      mul_div_assoc]
    have h0 : 0 ≤ ∫ t in Ioi (0 : ℝ), t ^ (i + 1) * (1 + A * t) ^ (-p) :=
      setIntegral_nonneg measurableSet_Ioi fun t (ht : 0 < t) => by positivity
    have h1 := mul_le_mul_of_nonneg_left hb (show (0 : ℝ) ≤ i + 1 by positivity)
    nlinarith [mul_nonneg h0 (mul_nonneg hA.le (show (0 : ℝ) ≤ i + 1 by positivity))]

theorem inv_pow_le_laplace (i : ℕ) {q : ℝ} (hq : 0 ≤ q) : ENNReal.ofReal i.factorial * (ENNReal.ofReal q)⁻¹ ^ (i + 1) ≤
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ i * exp (-(q * t))) := by
  rcases hq.eq_or_lt with rfl | hq
  · refine le_top.trans ?_
    calc ⊤ = ∫⁻ _ in Ioi (1 : ℝ), 1 := by simp
      _ ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ i * exp (-(0 * t))) :=
        setLIntegral_mono' measurableSet_Ioi fun t (ht : 1 < t) => by
          simpa using ENNReal.one_le_ofReal.2 (one_le_pow₀ (n := i) ht.le)
      _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
  have e := integral_rpow_mul_exp_neg_mul_Ioi (a := i + 1) (by positivity) hq
  rw [Gamma_nat_eq_factorial, add_sub_cancel_right, ← Nat.cast_succ, rpow_natCast] at e
  simp_rw [rpow_natCast] at e
  have hi : IntegrableOn (fun t : ℝ => t ^ i * exp (-(q * t))) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [e]; positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun t (ht : 0 < t) => by positivity)), e, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), one_div, mul_comm]

/-- A nonnegative `Q` whose Laplace transform is at most `∏ (1 + A t)^(-a)` has bounded inverse moments. -/
theorem inverse_moment {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] (μ : Measure Z) [IsProbabilityMeasure μ]
    {Q : Z → ℝ} (hm : Measurable Q) (h0 : ∀ z, 0 ≤ Q z) {A w : ι → ℝ} {a : ℝ} (i : ℕ) (ha : 0 ≤ a)
    (hA : ∀ r, 0 ≤ A r) (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) (hwa : ∀ r, (i + 1) * w r < a)
    (hpos : ∀ r, 0 < w r → 0 < A r)
    (hL : ∀ t, 0 ≤ t → ∫ z, exp (-(Q z * t)) ∂μ ≤ ∏ r, (1 + A r * t) ^ (-a)) :
    ∫⁻ z, (ENNReal.ofReal (Q z))⁻¹ ^ (i + 1) ∂μ ≤
      ENNReal.ofReal ((∏ r, (w r / (A r * (a - (i + 1) * w r))) ^ w r) ^ (i + 1)) := by
  let f : ι → ℝ → ℝ≥0∞ := fun r t => ENNReal.ofReal (t ^ i * (1 + A r * t) ^ (-(a / w r)))
  have hf0 : ENNReal.ofReal i.factorial ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine (ENNReal.mul_le_mul_iff_right hf0 ENNReal.ofReal_ne_top).1 ?_
  have hq : ∀ r, 0 ≤ w r / (A r * (a - (i + 1) * w r)) := fun r => by
    have := hA r; have := sub_pos.2 (hwa r); have := hw0 r; positivity
  calc ENNReal.ofReal i.factorial * ∫⁻ z, (ENNReal.ofReal (Q z))⁻¹ ^ (i + 1) ∂μ
      ≤ ∫⁻ z, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ i * exp (-(Q z * t))) ∂volume ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun z => inv_pow_le_laplace i (h0 z)
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z, ENNReal.ofReal (t ^ i * exp (-(Q z * t))) ∂μ :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∏ r, f r t ^ w r := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        have hi : Integrable (fun z => exp (-(Q z * t))) μ :=
          (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
            exact mul_nonneg (h0 z) ht0.le)
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (ae_of_all _ fun z => by positivity),
          integral_const_mul]
        refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL t ht0.le) (by positivity))).trans ?_
        have hb : ∀ r, 1 ≤ 1 + A r * t := fun r => le_add_of_nonneg_right (mul_nonneg (hA r) ht0.le)
        have hb0 : ∀ r, 0 < 1 + A r * t := fun r => zero_lt_one.trans_le (hb r)
        have e : t ^ i = ∏ r, (t ^ i) ^ w r := by rw [← rpow_sum_of_pos (by positivity), hw1, rpow_one]
        rw [e, ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun r _ => by have := hb0 r; positivity]
        refine Finset.prod_le_prod' fun r _ => ?_
        have := hb0 r
        rcases (hw0 r).eq_or_lt with h1 | h1
        · rw [← h1, ENNReal.rpow_zero, rpow_zero, one_mul, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (rpow_le_one_of_one_le_of_nonpos (hb r) (neg_nonpos.2 ha))
        · simp only [f]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h1.le, mul_rpow (by positivity) (by positivity),
            ← rpow_mul this.le, neg_mul, div_mul_cancel₀ _ h1.ne']
    _ ≤ ∏ r, (∫⁻ t in Ioi (0 : ℝ), f r t) ^ w r :=
        ENNReal.lintegral_prod_norm_pow_le _ (fun r _ => Measurable.aemeasurable (by simp only [f]; fun_prop))
          hw1 fun r _ => hw0 r
    _ ≤ ∏ r, ENNReal.ofReal (((i.factorial : ℝ) * (w r / (A r * (a - (i + 1) * w r))) ^ (i + 1)) ^ w r) := by
        refine Finset.prod_le_prod' fun r _ => ?_
        rcases (hw0 r).eq_or_lt with h1 | h1
        · rw [← h1]; simp
        have hA' := hpos r h1
        have hn := sub_pos.2 (hwa r)
        obtain ⟨hi, hb⟩ := beta_le hA' i (a / w r) ((lt_div_iff₀ h1).2 (hwa r))
        have := hq r
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) h1.le]
        refine ENNReal.rpow_le_rpow ?_ h1.le
        simp only [f]
        rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2
          (ae_of_all _ fun t (ht : 0 < t) => by positivity))]
        refine ENNReal.ofReal_le_ofReal (hb.trans (le_of_eq ?_))
        rw [div_eq_mul_inv, ← inv_pow]; congr 2; field_simp
    _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun r _ => by have := hq r; positivity,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : ∀ r, ((i.factorial : ℝ) * (w r / (A r * (a - (i + 1) * w r))) ^ (i + 1)) ^ w r =
            (i.factorial : ℝ) ^ w r * ((w r / (A r * (a - (i + 1) * w r))) ^ w r) ^ (i + 1) := fun r => by
          have := hq r
          rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_natCast, ← rpow_mul this,
            ← rpow_mul this, mul_comm (w r)]
        simp_rw [this]
        rw [Finset.prod_mul_distrib, ← rpow_sum_of_pos (by positivity), hw1, rpow_one, Finset.prod_pow]

end LowerBounds.Reject.Checked
