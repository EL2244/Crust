import MoulinTracked.Proof.Signs.Ph2OraRs
import Moulin.Proof.Renyi.ChaosWick3

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Lines35.Quad

open Moulin.Proof.Renyi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Matrix ι ι ℝ}

def qf (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ J *ᵥ x

lemma qf_update (hs : Jᵀ = J) (h0 : ∀ i, J i i = 0) (x : ι → ℝ) (i : ι) (s : ℝ) :
    qf J (Function.update x i s) = qf J (Function.update x i 0) + 2 * (J *ᵥ Function.update x i 0) i * s := by
  have e : Function.update x i s = Function.update x i 0 + s • Pi.single i (1 : ℝ) := by
    funext j; by_cases h : j = i
    · subst h; simp
    · simp [h]
  set y := Function.update x i 0
  have h1 : y ⬝ᵥ J *ᵥ Pi.single i (1 : ℝ) = (J *ᵥ y) i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_single, mul_one]
  have h2 : (J *ᵥ Pi.single i (1 : ℝ)) i = 0 := by simp [h0]
  rw [e, qf, qf, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, h1,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, single_dotProduct, single_dotProduct, h2]
  simp only [smul_eq_mul]; ring

lemma one_step (a b σ : ℝ) (hσ : σ ^ 2 = 1) :
    ENNReal.ofReal (Real.exp (a + b * σ)) + ENNReal.ofReal (Real.exp (a + b * -σ)) ≤
      2 * ∫⁻ z, ENNReal.ofReal (Real.exp (a + b * z)) ∂γ1 := by
  have hi : Integrable (fun z => Real.exp (a + b * z)) γ1 := by
    simp only [Real.exp_add]; exact (integrable_exp_mul_gaussianReal b).const_mul _
  have hm := mgf_gaussianReal (p := γ1) (X := id) (μ := 0) (v := 1) HasLaw.id b
  have hv : ∫ z, Real.exp (a + b * z) ∂γ1 = Real.exp a * Real.exp (b ^ 2 / 2) := by
    simp only [Real.exp_add]
    rw [integral_const_mul]
    congr 1
    simpa [mgf] using hm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le), hv,
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := Real.cosh_le_exp_half_sq (b * σ)
  rw [Real.cosh_eq, mul_pow, hσ, mul_one] at hc
  rw [Real.exp_add, Real.exp_add, mul_neg]
  nlinarith [Real.exp_pos a]

def mix (s : Finset ι) (ζ : ι → Bool) (g : ι → ℝ) : ι → ℝ := fun i => if i ∈ s then g i else sgn ζ i

noncomputable def ex (J : Matrix ι ι ℝ) (t : ℝ) (x : ι → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (t * qf J x))

lemma meas_ex (t : ℝ) : Measurable (ex J t) := by
  unfold ex qf dotProduct mulVec dotProduct
  fun_prop

lemma meas_mix (s : Finset ι) (ζ : ι → Bool) : Measurable (mix s ζ) :=
  Measurable.of_eval fun i => by
    unfold mix; split_ifs
    exacts [measurable_pi_apply i, measurable_const]

lemma step (hs : Jᵀ = J) (h0 : ∀ i, J i i = 0) (t : ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) :
    ∑ ζ, ∫⁻ g, ex J t (mix s ζ g) ∂γ ι ≤ ∑ ζ, ∫⁻ g, ex J t (mix (insert i s) ζ g) ∂γ ι := by
  let f : (ι → Bool) ≃ (ι → Bool) := Function.Involutive.toPerm (fun ζ => Function.update ζ i (!ζ i)) fun ζ => by simp
  have m : ∀ s ζ, Measurable fun g => ex J t (mix s ζ g) := fun s ζ => (meas_ex (J := J) t).comp (meas_mix s ζ)
  have e1 : ∀ ζ, ∫⁻ g, ex J t (mix (insert i s) ζ g) ∂γ ι =
      ∫⁻ g, ∫⁻ z, ex J t (Function.update (mix s ζ g) i z) ∂γ1 ∂γ ι := fun ζ => by
    have hr := Signs.Ora.pi_resample (I := ι) γ1 i
    conv_lhs => rw [γ, ← hr]
    rw [lintegral_map (m _ ζ) measurable_update', lintegral_prod (fun p : (ι → ℝ) × ℝ => ex J t (mix (insert i s) ζ (Function.update p.1 i p.2)))
      ((m _ ζ).comp measurable_update').aemeasurable]
    refine lintegral_congr fun g => lintegral_congr fun z => congrArg _ (funext fun j => ?_)
    by_cases h : j = i
    · subst h; simp [mix]
    · simp [mix, h]
  refine (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by norm_num)).1 ?_
  rw [two_mul]
  conv_lhs => arg 1; rw [← f.sum_comp]
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun ζ _ => ?_
  rw [e1, ← lintegral_add_left (m _ _), ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun g => ?_
  have a1 : mix s ζ g = Function.update (mix s ζ g) i (sgn ζ i) := by
    rw [eq_comm, Function.update_eq_self_iff]; simp [mix, hi]
  have a2 : mix s (f ζ) g = Function.update (mix s ζ g) i (-sgn ζ i) := by
    show mix s (Function.update ζ i (!ζ i)) g = _
    funext j; by_cases h : j = i
    · subst h; simp only [mix, hi, if_false, Function.update_self, sgn]
      cases ζ j <;> simp
    · simp [mix, h, sgn]
  have key := one_step (t * qf J (Function.update (mix s ζ g) i 0)) (t * (2 * (J *ᵥ Function.update (mix s ζ g) i 0) i))
    (sgn ζ i) (by unfold sgn; split <;> norm_num)
  have u : ∀ z, ex J t (Function.update (mix s ζ g) i z) = ENNReal.ofReal (Real.exp
      (t * qf J (Function.update (mix s ζ g) i 0) + t * (2 * (J *ᵥ Function.update (mix s ζ g) i 0) i) * z)) := fun z => by
    rw [ex, qf_update hs h0]; congr 2; ring
  simp only [u]
  rw [a2, u, add_comm]
  conv_lhs => arg 1; rw [a1, u]
  exact key

theorem signs_le (hs : Jᵀ = J) (h0 : ∀ i, J i i = 0) (t : ℝ) :
    ∑ ζ : ι → Bool, ex J t (sgn ζ) ≤ 2 ^ Fintype.card ι * ∫⁻ g, ex J t g ∂γ ι := by
  have h : ∀ s : Finset ι, ∑ ζ : ι → Bool, ex J t (sgn ζ) ≤ ∑ ζ, ∫⁻ g, ex J t (mix s ζ g) ∂γ ι := fun s => by
    induction s using Finset.induction_on with
    | empty => exact le_of_eq (sum_congr rfl fun ζ _ => by simp [show ∀ g, mix ∅ ζ g = sgn ζ from fun g => by funext; simp [mix]])
    | insert i s hi ih => exact ih.trans (step hs h0 t hi)
  refine (h univ).trans (le_of_eq ?_)
  simp [show ∀ (ζ : ι → Bool) g, mix univ ζ g = g from fun ζ g => by funext; simp [mix]]

lemma gauss_sq {a : ℝ} (ha : 2 * a < 1) : Integrable (fun z => Real.exp (a * z ^ 2)) γ1 ∧
    ∫ z, Real.exp (a * z ^ 2) ∂γ1 = Real.exp (-(Real.log (1 - 2 * a) / 2)) := by
  have hb : 0 < 1 / 2 - a := by linarith
  have e : ∀ z, gaussianPDFReal 0 1 z * Real.exp (a * z ^ 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * z ^ 2) :=
    fun z => by
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  constructor
  · rw [γ1, gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, e]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, e]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      show (2 * Real.pi)⁻¹ * (Real.pi / (1 / 2 - a)) = (1 - 2 * a)⁻¹ by
        have : 1 - 2 * a ≠ 0 := by linarith
        have : 1 - a * 2 ≠ 0 := by linarith
        field_simp,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos (inv_pos.2 (by linarith)), Real.log_inv]
    congr 1; ring

theorem gauss_eq {U : Matrix ι ι ℝ} {ν : ι → ℝ} (hU : U * Uᵀ = 1) (hJ : J = U * diagonal ν * Uᵀ) {t : ℝ}
    (h : ∀ i, 2 * (t * ν i) < 1) :
    ∫⁻ g, ex J t g ∂γ ι = ENNReal.ofReal (Real.exp (∑ i, -(Real.log (1 - 2 * (t * ν i)) / 2))) := by
  have hU' : Uᵀ * U = 1 := mul_eq_one_comm.1 hU
  rw [← (Wick.gauss_rot_inv U hU).lintegral_comp (meas_ex t)]
  have e : ∀ g, ex J t (U *ᵥ g) = ENNReal.ofReal (∏ i, Real.exp (t * ν i * g i ^ 2)) := fun g => by
    rw [ex, qf, hJ, mulVec_mulVec, Matrix.mul_assoc, hU', Matrix.mul_one, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, mulVec_mulVec, hU', one_mulVec, ← Real.exp_sum]
    congr 2
    simp only [dotProduct, mulVec_diagonal, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [γ, ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (f := fun i z => Real.exp (t * ν i * z ^ 2))
      fun i => (gauss_sq (h i)).1) (ae_of_all _ fun g => prod_nonneg fun _ _ => (Real.exp_pos _).le),
    Real.exp_sum]
  congr 1
  exact (integral_fintype_prod_eq_prod (fun i z => Real.exp (t * ν i * z ^ 2))).trans
    (prod_congr rfl fun i _ => (gauss_sq (h i)).2)

end MoulinTracked.Proof.Lines35.Quad
