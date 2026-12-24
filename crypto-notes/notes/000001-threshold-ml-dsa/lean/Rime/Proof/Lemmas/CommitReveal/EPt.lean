import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Hints.Smooth

open MeasureTheory
open scoped ENNReal BigOperators Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.CommitReveal.Ent
open Rime.Lemmas.Hints

section general
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [AddCommGroup G] [Fintype G]

lemma ghat_anti {s s' : ι → ℝ} (h0 : ∀ i, 0 < s' i) (h : ∀ i, s' i ≤ s i) (ξ : ι → ℝ) :
    ghat s ξ ≤ ghat s' ξ := by
  unfold ghat
  refine Real.exp_le_exp.2 ?_
  have : ∑ i, s' i ^ 2 * ξ i ^ 2 ≤ ∑ i, s i ^ 2 * ξ i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (h0 i).le (h i) 2) (sq_nonneg _)
  have hπ : 0 ≤ 2 * Real.pi ^ 2 := by positivity
  nlinarith

lemma eps_anti (Abar : (ι → ℤ) →+ G) {s s' : ι → ℝ} (h0 : ∀ i, 0 < s' i) (h : ∀ i, s' i ≤ s i) :
    eps Abar s ≤ eps Abar s' :=
  ENNReal.tsum_le_tsum fun ξ => ENNReal.ofReal_le_ofReal (ghat_anti h0 h ξ)

noncomputable def Zc (s u : ι → ℝ) : ℝ := ∏ i, theta (s i) (u i) / (s i * √(2 * Real.pi))

lemma Zc_pos {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) : 0 < Zc s u :=
  Finset.prod_pos fun i _ => div_pos (theta_pos (hs i) _) (by have := hs i; positivity)

lemma phi_eq {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) (z : ι → ℤ) :
    phi s (fun i => z i - u i) = Zc s u * ∏ i, dpm (s i) (u i) (z i) := by
  unfold phi Zc
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := (theta_pos (hs i) (u i)).ne'
  unfold phi1 dpm
  field_simp

lemma coset_mass (Abar : (ι → ℤ) →+ G) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) (om : G) :
    D s u {z | Abar z = om} = ENNReal.ofReal (cosetSum Abar s u om / Zc s u) := by
  have hZ := Zc_pos hs u
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet, cosetSum,
    ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg]
  · refine tsum_congr fun z => ?_
    by_cases hz : Abar z = om
    · rw [Set.indicator_of_mem (by exact hz), if_pos hz, D_singleton, phi_eq hs,
        mul_div_cancel_left₀ _ hZ.ne']
    · rw [Set.indicator_of_notMem (by exact hz), if_neg hz]; simp
  · intro z
    refine div_nonneg ?_ hZ.le
    split_ifs
    exacts [(phi_pos hs _).le, le_rfl]
  · exact (summable_coset Abar hs u om).div_const _

end general

end Rime.Lemmas.CommitReveal.Ent
