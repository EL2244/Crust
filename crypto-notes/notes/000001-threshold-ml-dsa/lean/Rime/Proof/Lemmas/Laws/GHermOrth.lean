import Rime.Proof.Lemmas.Laws.GDefs

open MeasureTheory ProbabilityTheory Polynomial Finset
open scoped Nat ENNReal NNReal

namespace Mldsa.LawG

lemma hasDerivAt_pdf (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  rw [gaussianPDFReal_def]
  have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) (-x) x := by
    have := (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2 * ((1 : ℝ≥0) : ℝ))
    refine this.congr_deriv ?_
    simp
    ring
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹
  refine h2.congr_deriv ?_
  ring

lemma integrable_pdf_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hf : Integrable f γ1) : Integrable (fun x => gaussianPDFReal 0 1 x • f x) := by
  have h := hf
  rw [γ1, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)] at h
  simpa [toReal_gaussianPDF] using h

theorem stein_general {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf : Integrable f γ1) (hf' : Integrable f' γ1)
    (hxf : Integrable (fun x => x • f x) γ1) : ∫ x, x • f x ∂γ1 = ∫ x, f' x ∂γ1 := by
  have hD : ∀ x, HasDerivAt (fun x => gaussianPDFReal 0 1 x • f x)
      (gaussianPDFReal 0 1 x • (f' x - x • f x)) x := by
    intro x
    refine ((hasDerivAt_pdf x).smul (hd x)).congr_deriv ?_
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hD (integrable_pdf_smul (hf'.sub hxf))
    (integrable_pdf_smul hf)
  rw [← integral_gaussianReal_eq_integral_smul one_ne_zero, integral_sub hf' hxf] at h0
  exact (sub_eq_zero.mp h0).symm

end Mldsa.LawG
