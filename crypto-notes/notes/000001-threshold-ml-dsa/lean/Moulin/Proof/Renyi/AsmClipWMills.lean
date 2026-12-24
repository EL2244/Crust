import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Moulin.Proof.Renyi.Clip

theorem mills {v a : ℝ} (hv : 0 < v) (hk : 1 < a / v) :
    ∫ x, max (Real.exp (-x - a) - 1) 0 ∂(gaussianReal 0 v.toNNReal) ≤
      (√(2 * Real.pi * v))⁻¹ * Real.exp (-a ^ 2 / (2 * v)) / (a / v * (a / v - 1)) := by
  set k := a / v with hkdef
  have hv' : v.toNNReal ≠ 0 := by simpa using hv
  have hneg : (gaussianReal 0 v.toNNReal).map (fun x => -x) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_neg]; simp
  rw [← hneg, integral_map (by fun_prop) (by fun_prop), integral_gaussianReal_eq_integral_smul hv']
  set C := (√(2 * Real.pi * v))⁻¹ * Real.exp (-a ^ 2 / (2 * v)) with hC
  have hC0 : 0 ≤ C := by positivity
  have i1 : IntegrableOn (fun x => Real.exp ((1 - k) * x)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (by linarith) a
  have i2 : IntegrableOn (fun x => Real.exp (-k * x)) (Ioi a) :=
    integrableOn_exp_mul_Ioi (by linarith) a
  let G : ℝ → ℝ := fun x => C * (Real.exp ((k - 1) * a) * Real.exp ((1 - k) * x) -
    Real.exp (k * a) * Real.exp (-k * x))
  have iG : IntegrableOn G (Ioi a) := ((i1.const_mul _).sub (i2.const_mul _)).const_mul _
  have hle : ∀ x, gaussianPDFReal 0 v.toNNReal x • max (Real.exp (- -x - a) - 1) 0 ≤
      (Ioi a).indicator G x := by
    intro x
    rw [smul_eq_mul, neg_neg]
    by_cases hx : a < x
    · rw [indicator_of_mem (show x ∈ Ioi a from hx)]
      have h1 : 1 ≤ Real.exp (x - a) := Real.one_le_exp (by linarith)
      rw [max_eq_left (by linarith)]
      have h2 : gaussianPDFReal 0 v.toNNReal x ≤ C * Real.exp (-k * (x - a)) := by
        rw [gaussianPDFReal, Real.coe_toNNReal _ hv.le, hC, mul_assoc (√_)⁻¹,
          ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have : -a ^ 2 / (2 * v) + -k * (x - a) - -(x - 0) ^ 2 / (2 * v) = (x - a) ^ 2 / (2 * v) := by
          rw [hkdef]; field_simp; ring
        have h3 : 0 ≤ (x - a) ^ 2 / (2 * v) := by positivity
        linarith
      refine (mul_le_mul_of_nonneg_right h2 (by linarith)).trans (le_of_eq ?_)
      simp only [G, ← Real.exp_add]
      rw [mul_assoc, mul_sub, ← Real.exp_add, mul_one]
      congr 3 <;> ring
    · rw [indicator_of_notMem (show x ∉ Ioi a from hx)]
      have h1 : Real.exp (x - a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [max_eq_right (by linarith), mul_zero]
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => ?_)
    ((integrable_indicator_iff measurableSet_Ioi).2 iG) (ae_of_all _ hle)).trans (le_of_eq ?_)
  · exact smul_nonneg (gaussianPDFReal_nonneg _ _ _) (le_max_right _ _)
  · rw [integral_indicator measurableSet_Ioi]
    simp only [G]
    rw [integral_const_mul, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, integral_exp_mul_Ioi (by linarith), integral_exp_mul_Ioi (by linarith)]
    have e1 : Real.exp ((k - 1) * a) * Real.exp ((1 - k) * a) = 1 := by
      rw [← Real.exp_add]; simp [show (k - 1) * a + (1 - k) * a = 0 by ring]
    have e2 : Real.exp (k * a) * Real.exp (-k * a) = 1 := by
      rw [← Real.exp_add]; simp
    have hk0 : k ≠ 0 := by linarith
    have hk1 : k - 1 ≠ 0 := by linarith
    have hk2 : 1 - k ≠ 0 := by linarith
    have e3 : Real.exp ((k - 1) * a) * (-Real.exp ((1 - k) * a) / (1 - k)) = 1 / (k - 1) := by
      rw [← mul_div_assoc, mul_neg, e1]; field_simp; ring
    have e4 : Real.exp (k * a) * (-Real.exp (-k * a) / -k) = 1 / k := by
      rw [← mul_div_assoc, mul_neg, e2]; field_simp
    rw [e3, e4]; field_simp; ring

end Moulin.Proof.Renyi.Clip
