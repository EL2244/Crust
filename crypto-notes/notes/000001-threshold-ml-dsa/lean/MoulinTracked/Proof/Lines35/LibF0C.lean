import MoulinTracked.Proof.Lines35.LibLinesB
import MoulinTracked.Proof.Signs.MhC
import Moulin.Proof.Renyi.AdTame
import Moulin.Proof.Renyi.HermL5Closed
open MoulinTracked.Proof.Signs

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad

lemma FrK_congr {ι : Type} [Fintype ι] [DecidableEq ι] {d d' : ℕ → ℝ} {K : ℕ} (h : d K = d' K)
    (U : Matrix ι ι ℝ) : FrK d U 1 K = FrK d' U 1 K := by
  funext y; rw [herm_closed, herm_closed, h]

theorem projK_mix {ι Pt : Type} [Fintype ι] [DecidableEq ι] [Fintype Pt] [DecidableEq Pt] {XS : ℕ}
    (G : PLines ι Pt XS) (U : Matrix ι ι ℝ) (ρ : ℝ) (K : ℕ) :
    projK (G.srcInd U ρ) ρ K = ∑ A, (G.psrc U ρ).u A • projK ((G.psrc U ρ).S A) ρ K := by
  ext n
  rw [coeff_sum, projK_coeff]
  simp only [coeff_smul, smul_eq_mul, projK_coeff]
  split_ifs
  · rw [← mix_Ex, mul_sum, sum_div]
    exact sum_congr rfl fun A _ => by ring
  · simp

theorem split_sq {ι 𝔄 : Type} [Fintype ι] [DecidableEq ι] [Fintype 𝔄] (u : 𝔄 → ℝ) (hu : ∑ A, u A = 1)
    (f : 𝔄 → (ι → ℝ) → ℝ) (c : (ι → ℝ) → ℝ) (hf : ∀ A, Tame (f A)) (hc : Tame c) :
    ∑ A, u A * ∫ y, (f A y - c y) ^ 2 ∂(γ ι) =
      ∑ A, u A * ∫ y, (f A y - ∑ B, u B * f B y) ^ 2 ∂(γ ι) +
        ∫ y, ((∑ B, u B * f B y) - c y) ^ 2 ∂(γ ι) := by
  have tbar : Tame fun y => ∑ B, u B * f B y := Tame.sum _ fun B _ => (hf B).const_mul (u B)
  have pt : ∀ y, ∑ A, u A * (f A y - c y) ^ 2 =
      ∑ A, u A * (f A y - ∑ B, u B * f B y) ^ 2 + ((∑ B, u B * f B y) - c y) ^ 2 := fun y => by
    set fb := ∑ B, u B * f B y
    have h0 : ∑ A, u A * (f A y - fb) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu, one_mul, fb, sub_self]
    have e : ∀ A, u A * (f A y - c y) ^ 2 =
        u A * (f A y - fb) ^ 2 + 2 * (fb - c y) * (u A * (f A y - fb)) + u A * (fb - c y) ^ 2 :=
      fun A => by ring
    simp only [e, sum_add_distrib, ← mul_sum, h0, ← sum_mul, hu]
    ring
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun A _ => (((hf A).sub hc).pow 2).integrable.const_mul _]
  rw [← integral_finsetSum _ fun A _ => (((hf A).sub tbar).pow 2).integrable.const_mul _]
  rw [← integral_add (integrable_finsetSum _ fun A _ => (((hf A).sub tbar).pow 2).integrable.const_mul _)
    ((tbar.sub hc).pow 2).integrable]
  exact integral_congr_ae (ae_of_all _ fun y => pt y)

end MoulinTracked.Proof.Signs35
