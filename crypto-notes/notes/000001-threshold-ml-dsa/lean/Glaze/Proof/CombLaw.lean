import Glaze.Proof.Comb

/-! # Glaze, lemma 1: the law of the smoothed table has the comb's density -/
noncomputable section
namespace Glaze
open Real MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The comb's terms at a point are summable. -/
lemma summable_comb_terms (N : ℕ) (table : Fin N → ℝ) {D : ℝ} (hD : D ≠ 0) (x : ℝ) :
    Summable fun K : ℤ => ∑ J, (2 : ℝ) ^ (-(K + 1)) / N *
      gaussianPDFReal (-D ^ 2 / 2) (D ^ 2).toNNReal (x - (K * Real.log 2 + table J)) := by
  have hD2 : 0 < D ^ 2 := by positivity
  refine summable_sum fun J _ => ?_
  have h := ((summable_gauss_comb log_two_pos' hD2 (x - table J - D ^ 2 / 2)).mul_left
    (Real.exp (table J) / (2 * N) * (√(2 * π * D ^ 2))⁻¹)).mul_left (Real.exp (-x))
  refine h.congr fun K => ?_
  rw [← comb_term N D x (table J) hD K, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

instance (D : ℝ) : IsProbabilityMeasure (dither D) := by unfold dither; infer_instance

lemma gaussianPDFReal_shift (m a : ℝ) (v : NNReal) (x : ℝ) :
    gaussianPDFReal (m + a) v x = gaussianPDFReal m v (x - a) := by
  simp only [gaussianPDFReal]; congr 3; ring

theorem combLaw : CombLaw := by
  intro N table D hN hD
  have hD2 : 0 < D ^ 2 := by positivity
  set v : NNReal := (D ^ 2).toNNReal with hvdef
  have hv : v ≠ 0 := by simp [v]; positivity
  set a : ℤ × Fin N → ℝ := fun p => p.1 * Real.log 2 + table p.2 with hadef
  set w : ℤ × Fin N → ℝ≥0∞ := fun p => ENNReal.ofReal ((2 : ℝ) ^ (-(p.1 + 1)) / N) with hwdef
  have hatom : ∀ p, Measure.conv (w p • Measure.dirac (a p)) (dither D) =
      volume.withDensity (w p • gaussianPDF (-D ^ 2 / 2 + a p) v) := by
    intro p
    rw [Measure.conv, Measure.prod_smul_left, Measure.map_smul _ measurable_add.aemeasurable, Measure.dirac_prod,
      Measure.map_map measurable_add measurable_prodMk_left]
    rw [show ((fun x : ℝ × ℝ => x.1 + x.2) ∘ Prod.mk (a p)) = (fun y => a p + y) from rfl]
    rw [dither, gaussianReal_map_const_add, gaussianReal_of_var_ne_zero _ hv,
      withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  have hconv : Measure.conv (tableLaw N table) (dither D) =
      Measure.sum fun p => Measure.conv (w p • Measure.dirac (a p)) (dither D) := by
    rw [tableLaw, Measure.conv, Measure.prod_sum_left, Measure.map_sum measurable_add.aemeasurable]
    rfl
  rw [hconv]
  simp_rw [hatom]
  rw [← withDensity_tsum fun p => (measurable_gaussianPDF _ _).const_smul _]
  congr 1
  funext x
  rw [Pi.tsum_apply (Pi.summable.mpr fun _ => ENNReal.summable)]
  simp only [Pi.smul_apply, smul_eq_mul, w, gaussianPDF, a]
  have hnn : ∀ p : ℤ × Fin N, 0 ≤ (2 : ℝ) ^ (-(p.1 + 1)) / N *
      gaussianPDFReal (-D ^ 2 / 2) v (x - (p.1 * Real.log 2 + table p.2)) := fun p =>
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)
  calc ∑' p : ℤ × Fin N, ENNReal.ofReal ((2 : ℝ) ^ (-(p.1 + 1)) / N) *
        ENNReal.ofReal (gaussianPDFReal (-D ^ 2 / 2 + (p.1 * Real.log 2 + table p.2)) v x)
      = ∑' p : ℤ × Fin N, ENNReal.ofReal ((2 : ℝ) ^ (-(p.1 + 1)) / N *
          gaussianPDFReal (-D ^ 2 / 2) v (x - (p.1 * Real.log 2 + table p.2))) := by
        refine tsum_congr fun p => ?_
        rw [gaussianPDFReal_shift, ← ENNReal.ofReal_mul (by positivity)]
    _ = ∑' K : ℤ, ∑ J, ENNReal.ofReal ((2 : ℝ) ^ (-(K + 1)) / N *
          gaussianPDFReal (-D ^ 2 / 2) v (x - (K * Real.log 2 + table J))) := by
        exact (ENNReal.tsum_prod (f := fun (K : ℤ) (J : Fin N) => ENNReal.ofReal ((2 : ℝ) ^ (-(K + 1)) / N *
          gaussianPDFReal (-D ^ 2 / 2) v (x - (K * Real.log 2 + table J))))).trans
          (tsum_congr fun K => tsum_fintype _)
    _ = ∑' K : ℤ, ENNReal.ofReal (∑ J, (2 : ℝ) ^ (-(K + 1)) / N *
          gaussianPDFReal (-D ^ 2 / 2) v (x - (K * Real.log 2 + table J))) := by
        refine tsum_congr fun K => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun J _ => hnn (K, J)]
    _ = ENNReal.ofReal (combDensity N table D x) := by
        rw [combDensity, ENNReal.ofReal_tsum_of_nonneg (fun K => Finset.sum_nonneg fun J _ => hnn (K, J))
          (summable_comb_terms N table hD x)]

end Glaze
