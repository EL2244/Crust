import Rime.Proof.Lemmas.Gaussian.HintPeelA
import Rime.Proof.Lemmas.Gaussian.HintPeelD
import Rime.Proof.Lemmas.Gaussian.HintPeelE
open Rime.Lemmas.Hybrids

open scoped ENNReal BigOperators Classical
open MeasureTheory

namespace Rime.Lemmas.GaussianHints
open Rime.Lemmas.Hybrids (DG wP cond Nd nsq)
open Rime.Lemmas.Hybrids.GP (Nw SmA wd)
open Rime.Lemmas.GadgetBinding (piPMF piPMF_apply)

set_option linter.unusedSectionVars false

theorem peel_holds : Peel := by
  intro ι G κ _ _ _ _ _ _ Ab s0 s ε v o Y hY hA hw hε0 hε1 hg
  set n := Fintype.card κ with hn
  set U : ℝ≥0∞ := (Fintype.card G : ℝ≥0∞)⁻¹ with hU
  have hs : ∀ i, 0 < s i := fun i => (hw i).2.1
  have hS : SmA Ab s ε U := Peel.smA_of_good hA hw hε0 hg
  have hU0 : U ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
  have hUt : U ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast (Fintype.card_pos (α := G)).ne')
  have r2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hle1 : ∀ j, s j ≤ √2 * s j := fun j => by nlinarith [hs j]
  set s' : ι → ℝ := fun i => √((n : ℝ) + 1) * s i with hs'
  have a1 : (1 : ℝ) ≤ √((n : ℝ) + 1) := Real.one_le_sqrt.2 (by have := n.cast_nonneg (α := ℝ); linarith)
  have hs'p : ∀ i, 0 < s' i := fun i => mul_pos (by linarith) (hs i)
  have hle' : ∀ j, s j ≤ √2 * s' j := fun j => by
    have := hs j
    simp only [hs']
    nlinarith [mul_le_mul r2 a1 zero_le_one (by linarith)]
  set L := ENNReal.ofReal (1 - ε) * U with hL
  set Uu := ENNReal.ofReal (1 + ε) * U with hUu
  have hL0 : L ≠ 0 := mul_ne_zero (by simp; linarith) hU0
  have hLt : L ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUt
  have hUut : Uu ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUt
  have hcard : ∀ j, ((Y j).card : ℝ≥0∞) ≠ 0 := fun j => by
    simpa using (Finset.card_pos.2 (hY j)).ne'
  set M : Option κ → ℝ≥0∞ := fun j => Peel.massY Ab s (-v j) (o j) (Y j) with hM
  have hMb := fun j => Peel.massY_mem hS hle1 (-v j) (o j) (Y j)
  have hM0 : ∀ j, M j ≠ 0 := fun j h =>
    mul_ne_zero (hcard j) hL0 (le_antisymm ((hMb j).1.trans h.le) bot_le)
  have hMt : ∀ j, M j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hUut) (hMb j).2
  have hcL : ∀ j z, Hybrids.cond (DG s (-v j)) (fun r => Ab r - o j ∈ Y j) z =
      (if Ab z - o j ∈ Y j then Nw s (-v j) z else 0) / M j :=
    fun j z => Peel.cond_DG_eq hs (fun r => Ab r - o j ∈ Y j) (Peel.tot_ne_top hS hUt hle1 (-v j)) (hM0 j) z
  set V := ∑ j, v j with hV
  set Mn : (κ → G) → ℝ≥0∞ := fun p => Peel.massY Ab s' (-V) (∑ j, o j + ∑ j, p j) (Y none) with hMn
  have hMnb := fun p : κ → G => Peel.massY_mem hS hle' (-V) (∑ j, o j + ∑ j, p j) (Y none)
  have hMn0 : ∀ p, Mn p ≠ 0 := fun p h =>
    mul_ne_zero (hcard none) hL0 (le_antisymm ((hMnb p).1.trans h.le) bot_le)
  have hMnt : ∀ p, Mn p ≠ ⊤ := fun p =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hUut) (hMnb p).2
  have hcR : ∀ (p : κ → G) z, Hybrids.cond (DG s' (-V)) (fun r => Ab r - ∑ j, o j - ∑ j, p j ∈ Y none) z =
      (if Ab z - ∑ j, o j - ∑ j, p j ∈ Y none then Nw s' (-V) z else 0) / Mn p := fun p z => by
    simp only [sub_sub]
    exact Peel.cond_DG_eq hs'p (fun r => Ab r - (∑ j, o j + ∑ j, p j) ∈ Y none) (Peel.tot_ne_top hS hUt hle' (-V)) (hMn0 p) z
  set K := ∏ j, (M j)⁻¹ with hK
  set Yc := ∏ j : κ, ((Y (some j)).card : ℝ≥0∞) with hYc
  set Pc := ∏ j : κ, ((Y (some j)).card : ℝ≥0∞)⁻¹ with hPc
  set Yn := ((Y none).card : ℝ≥0∞) with hYn
  set E := ENNReal.ofReal (Renyi.Resp.e1 ε) with hE
  have hK0 : K ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ENNReal.inv_ne_zero.2 (hMt j)
  have hKt : K ≠ ⊤ := ENNReal.prod_ne_top fun j _ => ENNReal.inv_ne_top.2 (hM0 j)
  have hYc0 : Yc ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hcard (some j)
  have hYct : Yc ≠ ⊤ := ENNReal.prod_ne_top fun j _ => ENNReal.natCast_ne_top _
  have hPY : Pc * Yc = 1 := by
    rw [hPc, hYc, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => ENNReal.inv_mul_cancel (hcard (some j)) (ENNReal.natCast_ne_top _)
  have hLE : L * E = Uu := by
    rw [hL, hE, hUu, mul_right_comm, ← ENNReal.ofReal_mul (by linarith)]
    congr 2
    unfold Renyi.Resp.e1
    field_simp [show (1 : ℝ) - ε ≠ 0 by linarith]
  have hc0 : K * L ^ n * Yc * (Yn * L) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hK0 (pow_ne_zero _ hL0)) hYc0) (mul_ne_zero (hcard none) hL0)
  have hct : K * L ^ n * Yc * (Yn * L) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hKt (ENNReal.pow_ne_top hLt)) hYct)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hLt)
  set e := Fintype.equivFin κ
  have hNw : ∀ R, Nw (wd s (n + 1)) (-(v none + ∑ i, v (some (e.symm i)))) R = Nw s' (-V) R := fun R => by
    have h1 : wd s (n + 1) = s' := by funext i; simp [wd, hs']
    have h2 : v none + ∑ i, v (some (e.symm i)) = V := by
      rw [hV, Fintype.sum_option, e.symm.sum_comp fun j => v (some j)]
    rw [h1, h2]
  have key : ∀ (p : κ → G) (R : ι → ℤ), Peel.Sf Ab s n (fun i => v (some (e.symm i)))
      (fun i => p (e.symm i) + o (some (e.symm i))) (v none) R ∈
        Set.Icc (L ^ n * Nw s' (-V) R) (Uu ^ n * Nw s' (-V) R) := fun p R => by
    have h := Peel.Sf_mem hS hs n (fun i => v (some (e.symm i))) (fun i => p (e.symm i) + o (some (e.symm i)))
      (v none) R
    rw [hNw] at h
    exact h
  refine Peel.within_of_ratio _ _ _ _ hc0 hct ?_ ?_
  · rintro ⟨p, R⟩
    rw [Peel.PL_eq Ab s v o Y M hcL p R, Peel.PR_eq Ab s' V o Y hY Mn hcR p R]
    split_ifs
    · exact (Peel.ratio_alg n hPY (hMn0 p) (hMnt p) (hMnb p).1 (hMnb p).2 (key p R).1 (key p R).2 hLE).1
    · simp
  · rintro ⟨p, R⟩
    rw [Peel.PL_eq Ab s v o Y M hcL p R, Peel.PR_eq Ab s' V o Y hY Mn hcR p R]
    split_ifs
    · exact (Peel.ratio_alg n hPY (hMn0 p) (hMnt p) (hMnb p).1 (hMnb p).2 (key p R).1 (key p R).2 hLE).2
    · simp

end Rime.Lemmas.GaussianHints
