import Rime.Proof.Lemmas.Gaussian.HintDefs2
open Rime.Lemmas.Binding Rime.Lemmas.Hints Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (DG wP nsq)

set_option linter.unusedSectionVars false

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem rimeRho_eq (s m : ι → ℝ) (hs : ∀ i, 0 < s i) (z : ι → ℤ) :
    Hybrids.rho s (fun i => (z i : ℝ) - m i) = ∏ i, Hints.rho (s i) ((z i : ℝ) - m i) := by
  unfold Hybrids.rho nsq Hints.rho
  rw [← Real.exp_sum]
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := (hs i).ne'
  field_simp

theorem DG_eq_Dpmf (s m : ι → ℝ) (hs : ∀ i, 0 < s i) : DG s m = Dpmf s m hs := by
  ext z
  set T : ℝ := ∏ i, theta (s i) (m i) with hT
  have hTpos : 0 < T := Finset.prod_pos fun i _ => theta_pos (hs i) (m i)
  set K : ℝ≥0∞ := (ENNReal.ofReal T)⁻¹ with hK
  set g : (ι → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (Hybrids.rho s fun i => (z i : ℝ) - m i) with hg
  have hD : ∀ z, Dpmf s m hs z = g z * K := by
    intro z
    rw [Dpmf_apply, hg, hK, ← ENNReal.ofReal_inv_of_pos hTpos,
      ← ENNReal.ofReal_mul (by unfold Hybrids.rho; positivity), rimeRho_eq s m hs z]
    congr 1
    unfold dpm
    rw [Finset.prod_div_distrib, div_eq_mul_inv]
  have hK0 : K ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hKt : K ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simpa using hTpos)
  have hgs : ∑' z, g z = K⁻¹ := by
    have h1 : ∑' z, g z * K = 1 := by
      rw [← (Dpmf s m hs).tsum_coe]; exact tsum_congr fun z => (hD z).symm
    rw [ENNReal.tsum_mul_right] at h1
    exact ENNReal.eq_inv_of_mul_eq_one_left h1
  unfold DG wP
  rw [dif_pos ⟨by rw [hgs]; exact ENNReal.inv_ne_zero.mpr hKt, by rw [hgs]; exact ENNReal.inv_ne_top.mpr hK0⟩,
    PMF.normalize_apply, hgs, inv_inv, hD z]

theorem rhoM_diag (s : ι → ℝ) (hs : ∀ i, 0 < s i) (x : ι → ℝ) :
    rhoM (Matrix.diagonal fun i => s i ^ 2) x = Hybrids.rho s x := by
  unfold rhoM Hybrids.rho nsq
  have hinv : (Matrix.diagonal fun i => s i ^ 2)⁻¹ = Matrix.diagonal fun i => (s i ^ 2)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]; congr 1; funext i
    exact inv_mul_cancel₀ (pow_pos (hs i) 2).ne'
  rw [hinv]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  congr 1
  rw [neg_div, neg_div, neg_inj]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]; ring

end

theorem dGeq_holds : DGeq := by
  intro ι _ _ s hs
  refine ⟨fun m => DG_eq_Dpmf s m hs, ?_, fun m => ?_⟩
  · rw [DG_eq_Dpmf s 0 hs]; rfl
  · unfold DM DG
    congr 1; funext z
    rw [rhoM_diag s hs]

end Rime.Lemmas.GaussianHints
