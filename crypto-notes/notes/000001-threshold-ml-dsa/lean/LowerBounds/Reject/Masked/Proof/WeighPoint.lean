import LowerBounds.Reject.Masked.Proof.Defs
import LowerBounds.Reject.Gauss.Proof.Tail
/-! # The weighted mean of an exponential at one point, and a form of Hölder's inequality -/
noncomputable section
namespace LowerBounds.Reject.Masked.Weigh
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal NNReal InnerProductSpace

theorem tail_pos (K : ℝ) : 0 < tail K := by
  refine ENNReal.toReal_pos (fun h => ?_) (measure_ne_top _ _)
  have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
  simp at this

theorem moment_nonneg {K κ : ℝ} (hK : 0 < K) : 0 ≤ ∫ y in Set.Ioi K, y ^ (-κ) ∂gaussianReal 0 1 :=
  setIntegral_nonneg measurableSet_Ioi fun _ hy => rpow_nonneg (hK.trans hy).le _

theorem depth_rpow {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    depth K κ ^ (-κ) = (∫ y in Set.Ioi K, y ^ (-κ) ∂gaussianReal 0 1) / tail K := by
  rw [depth, ← rpow_mul (div_nonneg (moment_nonneg hK) (tail_pos K).le),
    show -1 / κ * -κ = 1 by field_simp, rpow_one]

theorem depth_nonneg {K κ : ℝ} (hK : 0 < K) : 0 ≤ depth K κ :=
  rpow_nonneg (div_nonneg (moment_nonneg hK) (tail_pos K).le) _

/-- The weighted mean of `exp(-χ Y)`, with a power in place of the exponential. -/
theorem tail_exp {K κ χ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hχ : 0 < χ) :
    ∫⁻ y in Set.Ioi K, ENNReal.ofReal (exp (-(χ * y)) / tail K) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (exp (-κ) * κ ^ κ * depth K κ ^ (-κ) * χ ^ (-κ)) := by
  have hi : IntegrableOn (fun y : ℝ => y ^ (-κ)) (Set.Ioi K) (gaussianReal 0 1) := by
    refine Measure.integrableOn_of_bounded (M := K ^ (-κ)) (measure_ne_top _ _) (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_of_nonneg (rpow_nonneg (hK.trans hy).le _)]
    exact rpow_le_rpow_of_nonpos hK (le_of_lt hy) (by linarith)
  have ht := tail_pos K
  set c := exp (-κ) * κ ^ κ * χ ^ (-κ) / tail K with hc
  have hc0 : 0 ≤ c := by positivity
  calc _ ≤ ∫⁻ y in Set.Ioi K, ENNReal.ofReal (c * y ^ (-κ)) ∂gaussianReal 0 1 := by
        refine setLIntegral_mono' measurableSet_Ioi fun y hy => ENNReal.ofReal_le_ofReal ?_
        have hy0 : 0 < y := hK.trans hy
        have := Gauss.exp_neg_le_rpow (mul_pos hχ hy0) hκ
        rw [div_rpow hκ.le (mul_pos hχ hy0).le, mul_rpow hχ.le hy0.le] at this
        rw [hc, div_mul_eq_mul_div, rpow_neg hχ.le, rpow_neg hy0.le]
        refine div_le_div_of_nonneg_right (this.trans_eq ?_) ht.le
        field_simp
    _ = ENNReal.ofReal (∫ y in Set.Ioi K, c * y ^ (-κ) ∂gaussianReal 0 1) := by
        refine (ofReal_integral_eq_lintegral_ofReal (hi.const_mul c) ?_).symm
        exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy =>
          mul_nonneg hc0 (rpow_nonneg (hK.trans hy).le _))
    _ = _ := by rw [integral_const_mul, depth_rpow hK hκ, hc]; congr 1; ring

theorem lintegral_exp (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (exp x) ∂gaussianReal 0 v = ENNReal.ofReal (exp (v / 2)) := by
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := v) 1
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
  simp only [one_mul] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (exp_pos x).le)]
  simp only [mgf, one_mul, zero_add, one_pow, mul_one] at hm
  rw [hm]

/-- At a fixed point, the part of `v` along the unit vector `d` gives the power and the rest gives its variance. -/
theorem point {α : Type} [Fintype α] {d v : Euc α} (hd : ‖d‖ = 1) {K κ χ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hχ : 0 < χ)
    (hv : ⟪v, d⟫_ℝ = -χ) :
    ∫⁻ g in {g | K < ⟪d, g⟫_ℝ}, ENNReal.ofReal (exp ⟪v, g⟫_ℝ / tail K) ∂normal α ≤
      ENNReal.ofReal (exp (-κ) * κ ^ κ * depth K κ ^ (-κ) * χ ^ (-κ) * exp ((‖v‖ ^ 2 - χ ^ 2) / 2)) := by
  set w := v + χ • d with hw
  have hdd : ⟪d, d⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hd, one_pow]
  have hdw : ⟪d, w⟫_ℝ = 0 := by rw [hw, inner_add_right, inner_smul_right, hdd, real_inner_comm, hv]; ring
  have hn : ‖w‖ ^ 2 = ‖v‖ ^ 2 - χ ^ 2 := by
    rw [hw, norm_add_sq_real, inner_smul_right, hv, norm_smul, hd, Real.norm_of_nonneg hχ.le]; ring
  let f : ℝ → ℝ≥0∞ := (Set.Ioi K).indicator fun y => ENNReal.ofReal (exp (-(χ * y)) / tail K)
  have mf : Measurable f := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hs : MeasurableSet {g : Euc α | K < ⟪d, g⟫_ℝ} := measurableSet_lt measurable_const (by fun_prop)
  have e : ∀ g : Euc α, {g : Euc α | K < ⟪d, g⟫_ℝ}.indicator (fun g => ENNReal.ofReal (exp ⟪v, g⟫_ℝ / tail K)) g =
      f ⟪d, g⟫_ℝ * ENNReal.ofReal (exp ⟪w, g⟫_ℝ) := fun g => by
    by_cases h : K < ⟪d, g⟫_ℝ
    · rw [Set.indicator_of_mem (show g ∈ {g : Euc α | K < ⟪d, g⟫_ℝ} from h)]
      simp only [f]
      rw [Set.indicator_of_mem (show ⟪d, g⟫_ℝ ∈ Set.Ioi K from h),
        ← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le (tail_pos K).le), div_mul_eq_mul_div, ← exp_add, hw,
        inner_add_left, real_inner_smul_left]
      congr 3; ring
    · rw [Set.indicator_of_notMem (show g ∉ {g : Euc α | K < ⟪d, g⟫_ℝ} from h)]
      simp only [f]
      rw [Set.indicator_of_notMem (show ⟪d, g⟫_ℝ ∉ Set.Ioi K from h), zero_mul]
  have mp : Measurable fun p : ℝ × ℝ => f p.1 * ENNReal.ofReal (exp p.2) := by fun_prop
  rw [← lintegral_indicator hs]
  simp_rw [e]
  rw [← lintegral_map mp (g := fun g : Euc α => (⟪d, g⟫_ℝ, ⟪w, g⟫_ℝ)) (by fun_prop), map_inner_pair hdw,
    lintegral_prod_mul (g := fun x => ENNReal.ofReal (exp x)) mf.aemeasurable (by fun_prop), lintegral_exp, hd, one_pow, Real.toNNReal_one,
    lintegral_indicator measurableSet_Ioi, Real.coe_toNNReal _ (sq_nonneg _), hn,
    ENNReal.ofReal_mul (by have := depth_nonneg (κ := κ) hK; positivity)]
  exact mul_le_mul_left (tail_exp hK hκ hχ) _

/-- Hölder's inequality on a probability space, for exponents that sum to at most 1. -/
theorem holder {Z ι : Type} [MeasurableSpace Z] [Fintype ι] (μ : Measure Z) [IsProbabilityMeasure μ] {f : ι → Z → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) {p : ι → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i ≤ 1) :
    ∫⁻ z, ∏ i, f i z ^ p i ∂μ ≤ ∏ i, (∫⁻ z, f i z ∂μ) ^ p i := by
  have := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (univ : Finset (Option ι))
    (f := fun o => o.elim (fun _ => 1) f) (fun o _ => by cases o <;> simp [(hf _).aemeasurable])
    (p := fun o => o.elim (1 - ∑ i, p i) p) (by simp [Fintype.sum_option])
    (fun o _ => by cases o <;> simp [h0, h1])
  simpa [Fintype.prod_option] using this

end LowerBounds.Reject.Masked.Weigh
