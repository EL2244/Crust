import Graupel.Proof.Rejection.HermSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Mldsa.LawG
namespace M2

lemma pdf_mul (t y : ℝ) : gaussianPDFReal 0 1 y * Real.exp (t * y ^ 2)
    = (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * y ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma integrable_sq {t : ℝ} (ht : t < 1 / 2) : Integrable (fun y : ℝ => Real.exp (t * y ^ 2)) gaussian₁ := by
  unfold gaussian₁
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have : (fun y : ℝ => (gaussianPDF 0 1 y).toReal • Real.exp (t * y ^ 2))
      = fun y => (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - t) * y ^ 2) := by
    funext y
    rw [toReal_gaussianPDF, smul_eq_mul, pdf_mul]
  rw [this]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

lemma integral_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫ y, Real.exp (t * y ^ 2) ∂gaussian₁ = Real.exp (-(Real.log (1 - 2 * t)) / 2) := by
  have h1 : 0 < 1 - 2 * t := by linarith
  unfold gaussian₁
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, pdf_mul]
  rw [integral_const_mul, integral_gaussian]
  have hp : 0 < Real.pi := Real.pi_pos
  have hs : Real.exp (-(Real.log (1 - 2 * t)) / 2) = √((1 - 2 * t)⁻¹) := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← Real.exp_add,
      add_halves, Real.exp_neg, Real.exp_log h1]
  rw [hs, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have : (1 / 2 - t) ≠ 0 := by linarith
  have h2 : (1 - 2 * t) ≠ 0 := h1.ne'
  field_simp

lemma chern (ι : Type) [Fintype ι] {t : ℝ} (ht : t < 1 / 2) (c : ℝ) :
    (gaussian ι).real {y | c ≤ t * ∑ a, y a ^ 2} ≤
             Real.exp (-c - Fintype.card ι * (Real.log (1 - 2 * t) / 2)) := by
  have hprod : ∀ y : ι → ℝ, Real.exp (t * ∑ a, y a ^ 2) = ∏ a, Real.exp (t * y a ^ 2) := by
    intro y; rw [Finset.mul_sum, Real.exp_sum]
  have hint : Integrable (fun y : ι → ℝ => Real.exp (t * ∑ a, y a ^ 2)) (gaussian ι) := by
    simp only [hprod]
    exact Integrable.fintype_prod (f := fun _ y => Real.exp (t * y ^ 2)) fun _ => integrable_sq ht
  have hval : ∫ y, Real.exp (t * ∑ a, y a ^ 2) ∂(gaussian ι)
      = Real.exp (-(Fintype.card ι * (Real.log (1 - 2 * t) / 2))) := by
    simp only [hprod]
    unfold gaussian
    rw [integral_fintype_prod_eq_pow (fun y => Real.exp (t * y ^ 2)), integral_sq ht,
      ← Real.exp_nat_mul]
    congr 1; ring
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => (Real.exp_pos _).le) hint
    (Real.exp c)
  simp only [Real.exp_le_exp] at hm
  rw [hval] at hm
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg c, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos c),
    mul_comm]
  exact hm

lemma log_le {v : ℝ} (hv : 1 ≤ v) : Real.log v ≤ (v - v⁻¹) / 2 := by
  rw [← Real.sinh_log (by linarith)]
  exact Real.self_le_sinh_iff.mpr (Real.log_nonneg hv)

end M2

open Mldsa.LawG.M2 in
theorem herm_m2tail : HermSpec.M2Tail := by
  intro ι _ _ x hx
  set H : ℝ := (Fintype.card ι : ℝ) with hH
  have hH0 : 0 < H := by rw [hH]; exact_mod_cast Fintype.card_pos
  set a : ℝ := √(x / H) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hx2 : x = H * a ^ 2 := by
    rw [ha, Real.sq_sqrt (by positivity)]; field_simp
  have he : 2 * x / H = 2 * a ^ 2 := by rw [hx2]; field_simp
  have hv : 0 < 1 + 2 * a := by positivity
  set t : ℝ := a / (1 + 2 * a) with ht
  have ht0 : 0 ≤ t := by positivity
  have h12 : 1 - 2 * t = (1 + 2 * a)⁻¹ := by rw [ht]; field_simp; ring
  have htl : t < 1 / 2 := by
    have : 0 < (1 + 2 * a)⁻¹ := by positivity
    linarith
  have hsub : {y : ι → ℝ | 2 * a + 2 * x / H < |HermSpec.mq 2 y - 1|} ⊆
      {y | t * (H * (1 + 2 * a + 2 * a ^ 2)) ≤ t * ∑ i, y i ^ 2} ∪
      {y | -a * (H * (1 - 2 * a - 2 * a ^ 2)) ≤ -a * ∑ i, y i ^ 2} := by
    intro y hy
    simp only [Set.mem_setOf_eq, HermSpec.mq, he, ← hH] at hy
    rcases lt_abs.mp hy with h | h
    · left
      have : 1 + 2 * a + 2 * a ^ 2 < (∑ i, y i ^ 2) / H := by linarith
      rw [lt_div_iff₀ hH0] at this
      exact mul_le_mul_of_nonneg_left (by linarith) ht0
    · right
      have : (∑ i, y i ^ 2) / H < 1 - 2 * a - 2 * a ^ 2 := by linarith
      rw [div_lt_iff₀ hH0] at this
      show -a * _ ≤ -a * _
      nlinarith [mul_le_mul_of_nonneg_left this.le ha0]
  have hup := chern ι htl (t * (H * (1 + 2 * a + 2 * a ^ 2)))
  have hlo := chern ι (t := -a) (by linarith) (-a * (H * (1 - 2 * a - 2 * a ^ 2)))
  rw [← hH] at hup hlo
  have e1 : -(t * (H * (1 + 2 * a + 2 * a ^ 2))) - H * (Real.log (1 - 2 * t) / 2) ≤ -x := by
    rw [h12, Real.log_inv, hx2]
    have hl := log_le (v := 1 + 2 * a) (by linarith)
    have key : (1 + 2 * a - (1 + 2 * a)⁻¹) / 2 / 2 = t * (1 + 2 * a + 2 * a ^ 2) - a ^ 2 := by
      rw [ht]; field_simp; ring
    have : Real.log (1 + 2 * a) / 2 ≤ t * (1 + 2 * a + 2 * a ^ 2) - a ^ 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hH0.le]
  have e2 : -(-a * (H * (1 - 2 * a - 2 * a ^ 2))) - H * (Real.log (1 - 2 * -a) / 2) ≤ -x := by
    rw [hx2, show 1 - 2 * -a = 1 + 2 * a by ring]
    have hl := Real.le_log_one_add_of_nonneg (x := 2 * a) (by linarith)
    have key : 2 * (a - a ^ 2 - 2 * a ^ 3) ≤ 2 * (2 * a) / (2 * a + 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [pow_nonneg ha0 3, pow_nonneg ha0 4]
    have : a - a ^ 2 - 2 * a ^ 3 ≤ Real.log (1 + 2 * a) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hH0.le]
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ Real.exp (-x) + Real.exp (-x) :=
      add_le_add (hup.trans (Real.exp_le_exp.mpr e1)) (hlo.trans (Real.exp_le_exp.mpr e2))
    _ = 2 * Real.exp (-x) := by ring

end Mldsa.LawG
