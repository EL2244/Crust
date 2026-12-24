import Ml87.Glaze.JointTest.Proof.NonceMix
import Ml87.Glaze.Common.Tools.LatticeSum
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Pingo.Scores.Proof.Product`, cut to what is used here, with no constant changed.
/-! # Products of sums and integrals over a finite index -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Finset Classical Common JointTest JointTest.Proof
open scoped ENNReal
variable {ι X α β : Type} [Fintype ι] [MeasurableSpace X]

theorem tsum_fin_prod : ∀ (n : ℕ) (f : Fin n → β → ℝ≥0∞), ∑' x : Fin n → β, ∏ i, f i (x i) = ∏ i, ∑' b, f i b
  | 0, f => by simp
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ => β).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← tsum_fin_prod n,
      ← ENNReal.tsum_mul_right]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left]

theorem tsum_pi_prod (f : ι → β → ℝ≥0∞) : ∑' x : ι → β, ∏ i, f i (x i) = ∏ i, ∑' b, f i b := by
  let e := Fintype.equivFin ι
  rw [← e.symm.prod_comp, ← tsum_fin_prod, ← (e.arrowCongr (Equiv.refl β)).tsum_eq]
  exact tsum_congr fun x => by rw [← e.symm.prod_comp]; rfl

theorem lintegral_pi_prod (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ (fun i (x : ι → X) => f i (x i))
    (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => (hf i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

end Pingo.Scores.Proof
