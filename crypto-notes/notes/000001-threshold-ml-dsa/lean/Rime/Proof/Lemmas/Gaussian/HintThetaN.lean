import Rime.Proof.Lemmas.Gaussian.HintDefs
import Rime.Proof.Lemmas.Hints.RoundD

open scoped ENNReal BigOperators Classical Matrix MatrixOrder
open MeasureTheory ProbabilityTheory Matrix

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hints

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rhoM_pos (S : Matrix ι ι ℝ) (x : ι → ℝ) : 0 < rhoM S x := Real.exp_pos _

theorem pdfM_nonneg (S : Matrix ι ι ℝ) (x : ι → ℝ) : 0 ≤ pdfM S x :=
  div_nonneg (rhoM_pos S x).le (by positivity)

theorem continuous_rhoM (S : Matrix ι ι ℝ) : Continuous (rhoM S) := by
  unfold rhoM dotProduct mulVec dotProduct
  fun_prop

theorem continuous_pdfM (S : Matrix ι ι ℝ) : Continuous (pdfM S) :=
  (continuous_rhoM S).div_const _

theorem continuous_pdfM_sub (S : Matrix ι ι ℝ) (m : E ι) : Continuous fun x : E ι => pdfM S (x - m).ofLp :=
  (continuous_pdfM S).comp (by fun_prop)

theorem pdfM_sq {R : Matrix ι ι ℝ} (hR : 0 < R.det) (hs : Rᵀ = R) (x : ι → ℝ) :
    pdfM (R * R) (R *ᵥ x) = (R.det)⁻¹ * phi (fun _ => 1) x := by
  have hu : IsUnit R.det := hR.ne'.isUnit
  have h1 : R *ᵥ x ⬝ᵥ ((R * R)⁻¹ *ᵥ (R *ᵥ x)) = x ⬝ᵥ x := by
    rw [Matrix.mul_inv_rev, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one,
      dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, transpose_nonsing_inv, hs, nonsing_inv_mul _ hu,
      one_mulVec]
  unfold pdfM rhoM phi phi1 rho
  rw [h1, det_mul, Real.sqrt_mul_self hR.le, Finset.prod_div_distrib, ← Real.exp_sum, Finset.prod_const,
    Finset.card_univ, one_mul]
  have : ∑ i, -x i ^ 2 / (2 * (1 : ℝ) ^ 2) = -(x ⬝ᵥ x) / 2 := by
    rw [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]
  have := Real.pi_pos
  field_simp

theorem lintegral_mv {R : Matrix ι ι ℝ} (hR : 0 < R.det) {F : E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F (mv R x) = ENNReal.ofReal (R.det)⁻¹ * ∫⁻ y, F y := by
  have hd : LinearMap.det (Matrix.toEuclideanLin R) = R.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E ι))
    (f := Matrix.toEuclideanLin R) (by rw [hd]; exact hR.ne')
  rw [hd, abs_of_pos (inv_pos.mpr hR)] at h
  have h2 := lintegral_map (μ := (volume : Measure (E ι))) hF (mv R).continuous.measurable
  rw [← h2]
  change ∫⁻ y, F y ∂(Measure.map (Matrix.toEuclideanLin R) volume) = _
  rw [h, lintegral_smul_measure, smul_eq_mul]

theorem N_eq_pdf (m : E ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    N m S = volume.withDensity fun x : E ι => ENNReal.ofReal (pdfM S (x - m).ofLp) := by
  set R := CFC.sqrt S with hRd
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hP : R.PosSemidef := (CFC.sqrt_nonneg S).posSemidef
  have hs : Rᵀ = R := by simpa using hP.isHermitian.eq
  have hR : 0 < R.det := by
    refine lt_of_le_of_ne hP.det_nonneg fun h => ?_
    have := hS.det_pos
    rw [← hRR, det_mul, ← h, mul_zero] at this
    exact lt_irrefl _ this
  have h0 : stdGaussian (E ι) = volume.withDensity fun x : E ι => ENNReal.ofReal (phi (fun _ => 1) x.ofLp) := by
    have h := N_diag_eq_withDensity (0 : E ι) (s := fun _ => 1) fun _ => one_pos
    simp only [one_pow, diagonal_one, sub_zero] at h
    rw [← h]; exact multivariateGaussian_zero_one.symm
  have hm : Measurable fun x : E ι => ENNReal.ofReal (pdfM S (x - m).ofLp) :=
    ENNReal.measurable_ofReal.comp (continuous_pdfM_sub S m).measurable
  have hm' : Measurable fun x : E ι => ENNReal.ofReal (phi (fun _ => 1) x.ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [N_eq_map, lintegral_map hg (by fun_prop), h0, lintegral_withDensity_eq_lintegral_mul _ hm hg,
    lintegral_withDensity_eq_lintegral_mul _ hm' (by fun_prop),
    ← lintegral_add_left_eq_self (fun x => ((fun x : E ι => ENNReal.ofReal (pdfM S (x - m).ofLp)) * g) x) m]
  have hF : Measurable fun y : E ι => ENNReal.ofReal (pdfM S y.ofLp) * g (m + y) :=
    (ENNReal.measurable_ofReal.comp ((continuous_pdfM S).measurable.comp (by fun_prop))).mul (by fun_prop)
  have h1 := lintegral_mv hR hF
  have hc : ENNReal.ofReal (R.det)⁻¹ ≠ 0 := by simpa using hR
  simp only [mv_ofLp, ← hRR, pdfM_sq hR hs, ENNReal.ofReal_mul (inv_pos.mpr hR).le, mul_assoc] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top] at h1
  simp only [Pi.mul_apply, add_sub_cancel_left]
  rw [hRR] at h1
  exact h1

end Rime.Lemmas.GaussianHints
