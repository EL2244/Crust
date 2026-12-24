import Ml87.Common.Dist
import Ml87.Glaze.Common.Tools.Mean
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
-- A copy of `Adaptive.Proof.Refresh`, cut to what is used here, with no constant changed.
/-! Facts on a uniform draw: the mean of a function, and Hoeffding's lemma. -/
noncomputable section
namespace Adaptive.Refresh
open Classical Finset Common
open scoped ENNReal
variable {St K ι : Type} [Fintype K] [Nonempty K]

theorem card_pos' : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos

theorem mean_unif_ofReal (f : K → ℝ) (h : ∀ b, 0 ≤ f b) :
    mean (unif K) (fun b => ENNReal.ofReal (f b)) = ENNReal.ofReal ((∑ b, f b) / Fintype.card K) := by
  rw [mean, tsum_fintype, ENNReal.ofReal_div_of_pos card_pos', ENNReal.ofReal_sum_of_nonneg fun b _ => h b,
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul, mul_sum]
  simp

/-- Hoeffding's lemma for a uniform draw. -/
theorem hoeffding (f : K → ℝ) {a W : ℝ} (hW : 0 ≤ W) (h0 : ∑ k, f k = 0) (hf : ∀ k, f k ∈ Set.Icc a (a + W)) (t : ℝ) :
    (∑ k, Real.exp (t * f k)) / Fintype.card K ≤ Real.exp (t ^ 2 * W ^ 2 / 8) := by
  let _ : MeasurableSpace K := ⊤
  have : MeasurableSingletonClass K := ⟨fun _ => trivial⟩
  have hI : ∀ g : K → ℝ, ∫ k, g k ∂(PMF.uniformOfFintype K).toMeasure = (∑ k, g k) / Fintype.card K := by
    intro g
    rw [PMF.integral_eq_sum]
    simp [← mul_sum, div_eq_inv_mul]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := (PMF.uniformOfFintype K).toMeasure) (X := f) (a := a) (b := a + W)
    (measurable_from_top.aemeasurable) (Filter.Eventually.of_forall hf) (by rw [hI, h0, zero_div])).mgf_le t
  rw [ProbabilityTheory.mgf, hI] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  simp [abs_of_nonneg hW]; ring

end Adaptive.Refresh
