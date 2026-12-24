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

theorem PR_eq (Ab : (ι → ℤ) →+ G) (s' V : ι → ℝ) (o : Option κ → G) (Y : Option κ → Finset G)
    (hY : ∀ j, (Y j).Nonempty) (Mn : (κ → G) → ℝ≥0∞)
    (hc : ∀ (p : κ → G) z, Hybrids.cond (DG s' (-V)) (fun r => Ab r - ∑ j, o j - ∑ j, p j ∈ Y none) z =
      (if Ab z - ∑ j, o j - ∑ j, p j ∈ Y none then Nw s' (-V) z else 0) / Mn p) (p : κ → G) (R : ι → ℤ) :
    ((piPMF fun j : κ => PMF.uniformOfFinset (Y (some j)) (hY _)).bind fun p =>
        (Hybrids.cond (DG s' (-V)) fun r => Ab r - ∑ j, o j - ∑ j, p j ∈ Y none).map fun r => (p, r)) (p, R) =
      (∏ j : κ, ((Y (some j)).card : ℝ≥0∞)⁻¹) *
        if (∀ j, p j ∈ Y (some j)) ∧ Ab R - ∑ j, o j - ∑ j, p j ∈ Y none then Nw s' (-V) R / Mn p else 0 := by
  rw [PMF.bind_apply, tsum_eq_single p]
  · rw [map_pair_apply, if_pos rfl, piPMF_apply, hc]
    simp only [PMF.uniformOfFinset_apply]
    by_cases hall : ∀ j, p j ∈ Y (some j)
    · simp only [hall, if_true, implies_true, true_and]
      split_ifs <;> simp
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj), zero_mul, if_neg fun h => hj (h.1 j), mul_zero]
  · intro p' hp'
    rw [map_pair_apply, if_neg fun h => hp' h.symm, mul_zero]

theorem ratio_alg {K Sv N Mn Pc Yc Yn L Uu E : ℝ≥0∞} (n : ℕ) (hPY : Pc * Yc = 1) (hMn0 : Mn ≠ 0)
    (hMnt : Mn ≠ ⊤) (hMl : Yn * L ≤ Mn) (hMu : Mn ≤ Yn * Uu) (hSl : L ^ n * N ≤ Sv) (hSu : Sv ≤ Uu ^ n * N)
    (hLE : L * E = Uu) :
    K * L ^ n * Yc * (Yn * L) * (Pc * (N / Mn)) ≤ K * Sv ∧
      K * Sv ≤ K * L ^ n * Yc * (Yn * L) * E ^ (n + 1) * (Pc * (N / Mn)) := by
  have h1 : Mn * Mn⁻¹ = 1 := ENNReal.mul_inv_cancel hMn0 hMnt
  rw [div_eq_mul_inv]
  constructor
  · calc K * L ^ n * Yc * (Yn * L) * (Pc * (N * Mn⁻¹))
        = K * (L ^ n * N) * (Pc * Yc) * (Yn * L * Mn⁻¹) := by ring
      _ ≤ K * (L ^ n * N) * (Pc * Yc) * (Mn * Mn⁻¹) := by gcongr
      _ ≤ K * Sv := by rw [hPY, h1, mul_one, mul_one]; gcongr
  · calc K * Sv ≤ K * (Uu ^ n * N) := by gcongr
      _ = K * (Uu ^ n * N) * (Pc * Yc) * (Mn * Mn⁻¹) := by rw [hPY, h1, mul_one, mul_one]
      _ ≤ K * (Uu ^ n * N) * (Pc * Yc) * (Yn * Uu * Mn⁻¹) := by gcongr
      _ = K * ((L * E) ^ n * N) * (Pc * Yc) * (Yn * (L * E) * Mn⁻¹) := by rw [hLE]
      _ = _ := by ring

end Rime.Lemmas.GaussianHints.Peel
