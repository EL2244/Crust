import RimeCapped.Witness.ControlClaims
/-! # Two responses from one slot share its noise -/
noncomputable section
namespace RimeCapped.Wit
open Finset MeasureTheory ProbabilityTheory

/-- A linear form of independent standard normal values is normal. -/
theorem map_linear {ι : Type} [Fintype ι] (m : ℝ) (a : ι → ℝ) {v : ℝ} (hv : ∑ i, a i ^ 2 = v) {f : (ι → ℝ) → ℝ}
    (hf : ∀ ω, f ω = m + ∑ i, a i * ω i) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map f = gaussianReal m v.toNNReal := by
  obtain rfl : f = fun ω => m + ∑ i, a i * ω i := funext hf
  have hm : Measurable fun ω : ι → ℝ => m + ∑ i, a i * ω i := by fun_prop
  have : IsProbabilityMeasure ((Measure.pi fun _ : ι => gaussianReal 0 1).map fun ω => m + ∑ i, a i * ω i) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have h0 : 0 ≤ v := hv ▸ sum_nonneg fun _ _ => sq_nonneg _
  have one (i : ι) : ∫ x : ℝ, Complex.exp ((t * a i : ℝ) * x * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-(((t * a i) ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← charFun_apply_real, charFun_gaussianReal]; simp
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  have e (ω : ι → ℝ) : Complex.exp (t * ((m + ∑ i, a i * ω i : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * m * Complex.I) * ∏ i, Complex.exp ((t * a i : ℝ) * (ω i : ℂ) * Complex.I) := by
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    push_cast
    rw [mul_add, add_mul, mul_sum, sum_mul]
    exact congrArg _ (sum_congr rfl fun i _ => by ring)
  simp_rw [e]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp ((t * a i : ℝ) * (x : ℂ) * Complex.I))]
  simp_rw [one]
  rw [← Complex.exp_sum, ← Complex.exp_add, Real.coe_toNNReal _ h0, ← hv]
  congr 1
  push_cast
  rw [sum_mul, sum_div, sub_eq_add_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun i _ => by ring)

/-- The difference of two independent normal values with one law. -/
theorem map_sub_prod (m : ℝ) (v : NNReal) :
    ((gaussianReal m v).prod (gaussianReal m v)).map (fun y : ℝ × ℝ => y.1 - y.2) = gaussianReal 0 (v + v) := by
  have := gaussianReal_conv_gaussianReal (m₁ := m) (m₂ := -m) (v₁ := v) (v₂ := v)
  rw [add_neg_cancel, ← gaussianReal_map_neg, Measure.conv, ← Measure.map_id (μ := gaussianReal m v),
    Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id, Measure.map_map (by fun_prop) (by fun_prop)] at this
  rw [← this]
  congr 1

theorem shared : Shared := by
  intro υ p D S x c hp hE hD hc μ z
  have s0 : √p ^ 2 = p := Real.sq_sqrt hp.le
  have s1 : √(D - υ ^ 2 * c ^ 2 / p) ^ 2 = D - υ ^ 2 * c ^ 2 / p := Real.sq_sqrt (sub_nonneg.2 hE)
  have s2 : √(S - D) ^ 2 = S - D := Real.sq_sqrt (sub_nonneg.2 hD)
  have hE0 : 0 < υ ^ 2 * c ^ 2 / p := by rw [← mul_pow]; positivity
  have one (n : Fin 2) : μ.map (z n) = gaussianReal (υ * c * x) S.toNNReal := by
    have var : (υ * c * √p / p) ^ 2 + √(D - υ ^ 2 * c ^ 2 / p) ^ 2 + √(S - D) ^ 2 = S := by
      rw [s1, s2, div_pow, mul_pow _ (√p), s0]; field_simp; ring
    fin_cases n
    · refine map_linear _ ![υ * c * √p / p, √(D - υ ^ 2 * c ^ 2 / p), 0, √(S - D), 0] ?_ fun ω => ?_
      · simpa [Fin.sum_univ_five] using var
      · simp [z, response, Fin.sum_univ_five]; field_simp; ring
    · refine map_linear _ ![υ * c * √p / p, 0, √(D - υ ^ 2 * c ^ 2 / p), 0, √(S - D)] ?_ fun ω => ?_
      · simpa [Fin.sum_univ_five] using var
      · simp [z, response, Fin.sum_univ_five]; field_simp; ring
  have two : μ.map (z 0 - z 1) = gaussianReal 0 (2 * (S - υ ^ 2 * c ^ 2 / p)).toNNReal := by
    refine map_linear _ ![0, √(D - υ ^ 2 * c ^ 2 / p), -√(D - υ ^ 2 * c ^ 2 / p), √(S - D), -√(S - D)] ?_ fun ω => ?_
    · simp [Fin.sum_univ_five, s1, s2]; ring
    · simp [z, response, Fin.sum_univ_five]; ring
  refine ⟨one, two, fun h => ?_⟩
  have mz (n : Fin 2) : Measurable (z n) := by unfold z response; fun_prop
  have e := congrArg (Measure.map fun y : ℝ × ℝ => y.1 - y.2) h
  rw [Measure.map_map (by fun_prop) ((mz 0).prodMk (mz 1)), map_sub_prod] at e
  have := congrArg NNReal.toReal (gaussianReal_ext_iff.1 (two.symm.trans e)).2
  rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by linarith)] at this
  linarith
end RimeCapped.Wit
