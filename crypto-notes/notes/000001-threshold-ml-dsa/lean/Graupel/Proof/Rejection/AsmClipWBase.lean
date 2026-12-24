import Graupel.Proof.Rejection.Defs
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace Mldsa.LawG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Clip

omit [DecidableEq ι] in
lemma cw_sq_nonneg (u : ι → ℝ) : 0 ≤ normSq u := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq ι] in
lemma cw_meas_dot (u : ι → ℝ) : Measurable fun y : ι → ℝ => y ⬝ᵥ u := by
  unfold dotProduct; fun_prop

omit [DecidableEq ι] in
theorem map_dot (u : ι → ℝ) :
    (gaussian ι).map (fun y => y ⬝ᵥ u) = gaussianReal 0 (normSq u).toNNReal := by
  have := (Measure.isProbabilityMeasure_map_iff (μ := gaussian ι) (cw_meas_dot u).aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (cw_meas_dot u).aemeasurable (by fun_prop),
    charFun_gaussianReal]
  have e : ∀ y : ι → ℝ, Complex.exp (t * ((y ⬝ᵥ u : ℝ) : ℂ) * Complex.I) =
      ∏ a, Complex.exp (((t * u a : ℝ) : ℂ) * (y a : ℂ) * Complex.I) := by
    intro y
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct]
    push_cast
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp_rw [e]
  unfold gaussian
  rw [integral_fintype_prod_eq_prod
    (f := fun a (x : ℝ) => Complex.exp (((t * u a : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  rw [Real.coe_toNNReal _ (cw_sq_nonneg u)]
  unfold normSq
  push_cast
  simp only [mul_zero, zero_mul, zero_sub, one_mul, sum_neg_distrib]
  rw [sum_mul, sum_div]
  congr 1
  exact sum_congr rfl fun a _ => by ring

omit [DecidableEq ι] in
lemma integral_dot (u : ι → ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ y, f (y ⬝ᵥ u) ∂(gaussian ι) = ∫ x, f x ∂(gaussianReal 0 (normSq u).toNNReal) := by
  rw [← map_dot, integral_map (cw_meas_dot u).aemeasurable hf.aestronglyMeasurable]

omit [DecidableEq ι] in
lemma integral_exp_dot (u : ι → ℝ) (t d : ℝ) :
    ∫ y, Real.exp (t * (y ⬝ᵥ u) + d) ∂(gaussian ι) = Real.exp (t ^ 2 * normSq u / 2 + d) := by
  simp_rw [Real.exp_add]
  rw [integral_mul_const, integral_dot u (f := fun x => Real.exp (t * x)) (by fun_prop)]
  have := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (normSq u).toNNReal)) t
  rw [mgf] at this
  rw [this, Real.coe_toNNReal _ (cw_sq_nonneg u)]
  congr 2; ring

end Clip

end Mldsa.LawG
