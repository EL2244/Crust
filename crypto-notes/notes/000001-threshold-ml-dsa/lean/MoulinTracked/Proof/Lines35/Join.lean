import MoulinTracked.Proof.Lines35.Block
import MoulinTracked.Proof.Lines35.Data
import MoulinTracked.Proof.Lines35.LibR1BA
import MoulinTracked.Proof.Signs.MhC
import Moulin.Proof.Renyi.AdXiRes
open MoulinTracked.Proof.Signs

open MeasureTheory Finset
open scoped ENNReal

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 Moulin.Proof.Renyi.Ad.XiP

noncomputable def p2 (A : Signs) (k : ℕ) : MP (Fin H) :=
  if k ≤ 12 then projK (law.S A) rho k - FP (R1.dbarP R1.pPRO) V 1 k else projK (law.S A) rho k

noncomputable def rem : Fn := fun A y =>
  F A y - 1 - ∑ k ∈ R1.K1V, FrK (R1.dbarP R1.pPRO) V 1 k y - ∑ k ∈ T2, wick (p2 A k) y

lemma law_sym (A : Signs) : Signs.Sym (law.S A) := by rw [law_eq]; exact lines_sym lines V rho A

lemma p2_hom (A : Signs) (k : ℕ) : (p2 A k).IsHomogeneous k := by
  unfold p2; split
  · exact (projK_hom _ rho k).sub ((l2S0 (Fin H)).FP_hom _ V 1 k)
  · exact projK_hom _ rho k

lemma piece_ev {Ξ ι : Type} [Fintype Ξ] [Fintype ι] [DecidableEq ι] (S : Src Ξ ι) (hS : Signs.Sym S) (ρ : ℝ)
    (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (k : ℕ) : AllEv univ (projK S ρ k - FP d U 1 k) := by
  intro n hn i hi
  rcases Finset.mem_union.1 ((MvPolynomial.support_sub (p := projK S ρ k) (q := FP d U 1 k)) hn) with h | h
  · exact projK_allEv hS ρ k n h i hi
  · exact allEv_FP d U k n h i hi

lemma p2_ev (A : Signs) (k : ℕ) : AllEv univ (p2 A k) := by
  unfold p2; split
  · exact piece_ev _ (law_sym A) rho _ V k
  · exact projK_allEv (law_sym A) rho k

end MoulinTracked.Proof.Lines35
