import Rime.Proof.Lemmas.Gadget.Open
import Rime.Proof.Lemmas.Gaussian.HintPeelC
open Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.GaussianHints.Peel
open Rime.Lemmas.Hybrids (DG wP cond Nd nsq)
open Rime.Lemmas.Hybrids.GP (Nw Cn cosum SmA Nw_eq cosum_mem wd wd_one)
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply)

set_option linter.unusedSectionVars false

variable {ι G κ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup G] [Fintype G] [Fintype κ] [DecidableEq κ]

theorem term_eq (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (v : Option κ → ι → ℝ) (o : Option κ → G)
    (Y : Option κ → Finset G) (p : κ → G) (R : ι → ℤ) (t : κ → ι → ℤ) :
    (if p = (fun j => Ab (t j) - o (some j)) then
      (if Ab (R - ∑ j, t j) - o none ∈ Y none then Nw s (-v none) (R - ∑ j, t j) else 0) *
        ∏ j, (if Ab (t j) - o (some j) ∈ Y (some j) then Nw s (-v (some j)) (t j) else 0) else 0) =
    if (∀ j, p j ∈ Y (some j)) ∧ Ab R - ∑ j, o j - ∑ j, p j ∈ Y none then
      (∏ j, if Ab (t j) = p j + o (some j) then Nw s (-v (some j)) (t j) else 0) *
        Nw s (-v none) (R - ∑ j, t j) else 0 := by
  by_cases hp : p = fun j => Ab (t j) - o (some j)
  · subst hp
    have key : Ab (R - ∑ j, t j) - o none = Ab R - ∑ j, o j - ∑ j, (Ab (t j) - o (some j)) := by
      rw [map_sub, map_sum, Fintype.sum_option, Finset.sum_sub_distrib]; abel
    have hc : ∀ j, Ab (t j) = Ab (t j) - o (some j) + o (some j) := fun j => by abel
    rw [if_pos rfl, key]
    simp only [← hc, if_true]
    by_cases hall : ∀ j, Ab (t j) - o (some j) ∈ Y (some j)
    · by_cases hF : Ab R - ∑ j, o j - ∑ j, (Ab (t j) - o (some j)) ∈ Y none
      · rw [if_pos hF, if_pos ⟨hall, hF⟩]
        simp only [hall, if_true]
        rw [mul_comm]
      · rw [if_neg hF, if_neg fun h => hF h.2, zero_mul]
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), mul_zero, if_neg fun h => hj (h.1 j)]
  · rw [if_neg hp]
    have : ∃ j, p j ≠ Ab (t j) - o (some j) := by
      by_contra h; push Not at h; exact hp (funext h)
    obtain ⟨j, hj⟩ := this
    have h0 : (∏ j, if Ab (t j) = p j + o (some j) then Nw s (-v (some j)) (t j) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun h => hj (by rw [h]; abel))
    rw [h0, zero_mul, ite_self]

theorem PL_eq (Ab : (ι → ℤ) →+ G) (s : ι → ℝ) (v : Option κ → ι → ℝ) (o : Option κ → G)
    (Y : Option κ → Finset G) (M : Option κ → ℝ≥0∞)
    (hc : ∀ j z, Hybrids.cond (DG s (-v j)) (fun r => Ab r - o j ∈ Y j) z =
      (if Ab z - o j ∈ Y j then Nw s (-v j) z else 0) / M j) (p : κ → G) (R : ι → ℤ) :
    ((piPMF fun j => Hybrids.cond (DG s (-v j)) fun r => Ab r - o j ∈ Y j).map
        fun r => (fun j : κ => Ab (r (some j)) - o (some j), ∑ j, r j)) (p, R) =
      (∏ j, (M j)⁻¹) * if (∀ j, p j ∈ Y (some j)) ∧ Ab R - ∑ j, o j - ∑ j, p j ∈ Y none then
        Sf Ab s (Fintype.card κ) (fun i => v (some ((Fintype.equivFin κ).symm i)))
          (fun i => p ((Fintype.equivFin κ).symm i) + o (some ((Fintype.equivFin κ).symm i))) (v none) R
      else 0 := by
  set g : Option κ → (ι → ℤ) → ℝ≥0∞ := fun j z => if Ab z - o j ∈ Y j then Nw s (-v j) z else 0 with hg
  have hprod : ∀ r : Option κ → ι → ℤ, ∏ j, Hybrids.cond (DG s (-v j)) (fun r => Ab r - o j ∈ Y j) (r j) =
      (∏ j, (M j)⁻¹) * ∏ j, g j (r j) := fun r => by
    simp only [hc, div_eq_mul_inv, Finset.prod_mul_distrib, hg]; ring
  rw [PMF.map_apply]
  calc _ = ∑' r : Option κ → ι → ℤ, (∏ j, (M j)⁻¹) *
        (if (p, R) = ((fun j : κ => Ab (r (some j)) - o (some j)), ∑ j, r j) then ∏ j, g j (r j) else 0) :=
        tsum_congr fun r => by
          by_cases h : (p, R) = ((fun j : κ => Ab (r (some j)) - o (some j)), ∑ j, r j)
          · rw [if_pos h, if_pos h, piPMF_apply, hprod]
          · rw [if_neg h, if_neg h, mul_zero]
    _ = _ := ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [sum_option Ab o g p R]
  simp only [hg]
  simp_rw [term_eq Ab s v o Y p R]
  split_ifs with h
  · exact sum_kappa Ab s (fun j => v (some j)) (fun j => p j + o (some j)) (v none) R
  · exact tsum_zero

end Rime.Lemmas.GaussianHints.Peel
