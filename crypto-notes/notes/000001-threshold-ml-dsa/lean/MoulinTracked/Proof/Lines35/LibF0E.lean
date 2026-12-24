import MoulinTracked.Proof.Lines35.LibF0C
import Moulin.Proof.Renyi.AdPrimA
open MoulinTracked.Proof.Signs

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.PrimP

variable {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}

theorem two_columns (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (K : ℕ) (q : MP ι) :
    ∑ A, (G.psrc U ρ).u A * ∫ y, wick (projK ((G.psrc U ρ).S A) ρ K - q) y ^ 2 ∂(γ ι) =
      ∑ A, (G.psrc U ρ).u A *
          ∫ y, wick (projK ((G.psrc U ρ).S A) ρ K - projK (G.srcInd U ρ) ρ K) y ^ 2 ∂(γ ι) +
        ∫ y, wick (projK (G.srcInd U ρ) ρ K - q) y ^ 2 ∂(γ ι) := by
  simp only [(wickS0 ι).sub]
  rw [split_sq (G.psrc U ρ).u (G.psrc U ρ).sum_u (fun A => wick (projK ((G.psrc U ρ).S A) ρ K)) (wick q)
    (fun A => tame_wick _) (tame_wick _)]
  simp only [projK_mix G U ρ K, (wickS0 ι).sum, (wickS0 ι).smul]

end MoulinTracked.Proof.Signs35
