import MoulinTracked.Proof.Lines35.LibLinesB

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem srcInd_rot {Pt : Type} [Fintype Pt] [DecidableEq Pt] {XS : ℕ} (G : PLines ι Pt XS)
    (U : Matrix ι ι ℝ) (ρ : ℝ) (f : (ι → ℝ) → ℝ) :
    (G.srcInd U ρ).Ex f = ∑ θ : ι → LCoin XS, (1 / (Fintype.card (ι → LCoin XS) : ℝ)) *
      avg (fun ε => f (ρ • Moulin.Proof.Renyi.flip ε (U *ᵥ fun a => G.tl a (θ a) / G.σt))) := by
  unfold Src.Ex avg
  simp only [PLines.srcInd]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun θ _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  have e : (Fintype.card (ι → Bool) : ℝ) = 2 ^ Fintype.card ι := by simp
  rw [Fintype.card_prod, Nat.cast_mul, e]
  field_simp

end MoulinTracked.Proof.Signs35
