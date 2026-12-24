import Moulin.Proof.Renyi.LpBase

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi

namespace LpShift

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exp_dot (u z : ι → ℝ) : Real.exp (u ⬝ᵥ z) = ∏ i, Real.exp (u i * z i) := by
  rw [dotProduct, Real.exp_sum]

lemma integrable_exp (u : ι → ℝ) : Integrable (fun z => Real.exp (u ⬝ᵥ z)) (γ ι) := by
  simp_rw [exp_dot]
  exact Integrable.fintype_prod (f := fun i x => Real.exp (u i * x))
    fun i => integrable_exp_mul_gaussianReal (u i)

lemma integral_exp (u : ι → ℝ) : ∫ z, Real.exp (u ⬝ᵥ z) ∂γ ι = Real.exp (u ⬝ᵥ u / 2) := by
  simp_rw [exp_dot]
  unfold γ
  rw [integral_fintype_prod_eq_prod (f := fun i x => Real.exp (u i * x))]
  have : ∀ i, ∫ x, Real.exp (u i * x) ∂γ1 = Real.exp (u i * u i / 2) := fun i => by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (u i)
    simp only [mgf, id] at this
    rw [this]; congr 1; simp; ring
  simp_rw [this]
  rw [← Real.exp_sum, dotProduct, Finset.sum_div]

lemma measurable_lr (v : ι → ℝ) : Measurable (lr v) := by
  unfold lr dotProduct; fun_prop

lemma lr_pos (v z : ι → ℝ) : 0 < lr v z := Real.exp_pos _

lemma lr_rpow (v z : ι → ℝ) (s : ℝ) :
    lr v z ^ s = Real.exp (-(s * (v ⬝ᵥ v) / 2)) * Real.exp ((s • v) ⬝ᵥ z) := by
  rw [lr, ← Real.exp_mul, ← Real.exp_add, smul_dotProduct, smul_eq_mul]; congr 1; ring

lemma allMom_lr (v : ι → ℝ) : AllMom (γ ι) (lr v) := by
  intro p hp
  by_cases h0 : p = 0
  · subst h0; exact memLp_zero_iff_aestronglyMeasurable.2 (measurable_lr v).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff (measurable_lr v).aestronglyMeasurable h0 hp]
  simp_rw [Real.norm_of_nonneg (lr_pos v _).le, lr_rpow]
  exact (integrable_exp _).const_mul _

lemma one_var (c : ℝ) :
    γ1.withDensity (fun x => ENNReal.ofReal (Real.exp (c * x - c * c / 2))) = γ1.map (fun x => x + c) := by
  rw [gaussianReal_map_add_const, gaussianReal_of_var_ne_zero _ one_ne_zero, γ1,
    gaussianReal_of_var_ne_zero _ one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3
  simp; ring

lemma density (v : ι → ℝ) :
    (γ ι).withDensity (fun z => ENNReal.ofReal (lr v z)) = (γ ι).map (fun z => z + v) := by
  have e : (γ ι).map (fun z => z + v) = Measure.pi fun i => γ1.map (fun x => x + v i) := by
    unfold γ
    exact Measure.pi_map_pi (f := fun i x => x + v i) fun i => by fun_prop
  rw [e]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  simp_rw [← one_var, withDensity_apply _ (hs _)]
  have hi : ∀ i, Integrable (fun x => Real.exp (v i * x - v i * v i / 2)) γ1 := fun i => by
    simp_rw [sub_eq_add_neg, Real.exp_add]
    exact (integrable_exp_mul_gaussianReal (v i)).mul_const _
  have hl : ∀ z, lr v z = ∏ i, Real.exp (v i * z i - v i * v i / 2) := fun z => by
    rw [lr, ← Real.exp_sum, dotProduct, dotProduct, Finset.sum_div, Finset.sum_sub_distrib]
  rw [← ofReal_integral_eq_lintegral_ofReal (allMom_lr v).integrable.integrableOn
    (ae_of_all _ fun z => (lr_pos v z).le)]
  have hh : ∀ i, ∫⁻ x in s i, ENNReal.ofReal (Real.exp (v i * x - v i * v i / 2)) ∂γ1
      = ENNReal.ofReal (∫ x in s i, Real.exp (v i * x - v i * v i / 2) ∂γ1) := fun i =>
    (ofReal_integral_eq_lintegral_ofReal (hi i).integrableOn
      (ae_of_all _ fun z => (Real.exp_pos _).le)).symm
  simp_rw [hh]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le]
  congr 1
  unfold γ
  rw [Measure.restrict_pi_pi]
  simp_rw [hl]
  exact integral_fintype_prod_eq_prod (f := fun i x => Real.exp (v i * x - v i * v i / 2))

lemma integral_lr_mul (v : ι → ℝ) {g : (ι → ℝ) → ℝ} (hg : Measurable g) :
    ∫ z, lr v z * g z ∂γ ι = ∫ z, g (z + v) ∂γ ι := by
  rw [← integral_map (by fun_prop) hg.aestronglyMeasurable, ← density,
    integral_withDensity_eq_integral_toReal_smul (measurable_lr v).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (lr_pos v _).le, smul_eq_mul]

variable {J : Type} [DecidableEq J]

lemma measurable_rejW (R : Finset J) (gam : J → ℝ) (v : J → ι → ℝ) : Measurable (rejW R gam v) :=
  Finset.measurable_fun_prod _ fun _ _ =>
    measurable_const.add (measurable_const.mul (measurable_const.sub (measurable_lr _)))

lemma allMom_rejW (R : Finset J) (gam : J → ℝ) (v : J → ι → ℝ) : AllMom (γ ι) (rejW R gam v) := by
  induction R using Finset.induction_on with
  | empty =>
    have : rejW (∅ : Finset J) gam v = fun _ => 1 := by funext z; simp [rejW]
    rw [this]; exact AllMom.const 1
  | insert j R hj ih =>
    have : rejW (insert j R) gam v = fun z => (1 + gam j * (1 - lr (v j) z)) * rejW R gam v z := by
      funext z; simp [rejW, Finset.prod_insert hj]
    rw [this]
    exact ((AllMom.const _).add (((AllMom.const _).sub (allMom_lr _)).const_mul _)).mul ih

end LpShift

end Moulin.Proof.Renyi
