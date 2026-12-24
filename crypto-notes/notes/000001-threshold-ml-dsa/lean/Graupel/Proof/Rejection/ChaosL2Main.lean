import Graupel.Proof.Rejection.ChaosL2Comb
import Graupel.Proof.Rejection.ChaosL2Poly
open Graupel.Rejection.Abstract

open MeasureTheory Matrix Finset MvPolynomial

namespace Mldsa.LawG.L2P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

theorem FrK_eq (W : WickS ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) (hU : Uᵀ * U = 1) :
    FrK d U r K = wick (FP d U r K) := by
  have hf : (fun x => ∑ S ∈ powersetCard r (univ : Finset ι), chaos S K (dS d S) x) =
      wick (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)) := by
    funext x
    rw [W.sum]
    exact sum_congr rfl fun S _ => by rw [W.cp]
  unfold FrK FP
  rw [hf, W.pi_rot U _ hU]

theorem FP_hom (A : Alg ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) :
    (FP d U r K).IsHomogeneous K :=
  A.piP_hom K _ (A.lin_hom Uᵀ K _ (IsHomogeneous.sum _ _ K fun S _ => A.cp_hom S K (dS d S)))

theorem orth (A : Alg ι) (W : WickS ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r r' K K' : ℕ)
    (hU : Uᵀ * U = 1) (hK : K ≠ K') :
    ∫ y, FrK d U r K y * FrK d U r' K' y ∂(gaussian ι) = 0 := by
  rw [FrK_eq W d U r K hU, FrK_eq W d U r' K' hU, W.inner]
  exact A.orth_deg K K' _ _ (FP_hom A d U r K) (FP_hom A d U r' K') hK

theorem cp_orth (A : Alg ι) (d : ℕ → ℝ) (hd : d 0 = 0) (K : ℕ) (S S' : Finset ι) (h : S ≠ S') :
    fis (cp S K (dS d S)) (cp S' K (dS d S')) = 0 := by
  rw [A.fis_cp]
  refine sum_eq_zero fun m hm => ?_
  rw [mem_inter, mem_piAntidiag, mem_piAntidiag] at hm
  by_cases h1 : S ⊆ S'
  · have hex : ∃ i ∈ S', i ∉ S := by
      by_contra hc
      push Not at hc
      exact h (subset_antisymm h1 hc)
    obtain ⟨i, hi, hi'⟩ := hex
    have hm0 : m i = 0 := by
      by_contra hne
      exact hi' (hm.1.2 i hne)
    have hz : dS d S' m = 0 := by
      unfold dS
      exact prod_eq_zero hi (by rw [hm0, hd])
    rw [hz, mul_zero]
  · obtain ⟨i, hi, hi'⟩ := not_subset.1 h1
    have hm0 : m i = 0 := by
      by_contra hne
      exact hi' (hm.2.2 i hne)
    have hz : dS d S m = 0 := by
      unfold dS
      exact prod_eq_zero hi (by rw [hm0, hd])
    rw [hz, zero_mul]

theorem cp_self (A : Alg ι) (d : ℕ → ℝ) (K : ℕ) (S : Finset ι) :
    fis (cp S K (dS d S)) (cp S K (dS d S)) = aRK d S.card K := by
  rw [A.fis_cp, inter_self, ← nsq_dS]
  unfold nsq
  exact sum_congr rfl fun m _ => by ring

theorem Y_self (A : Alg ι) (d : ℕ → ℝ) (hd : d 0 = 0) (r K : ℕ) :
    fis (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S))
      (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)) =
      ((Fintype.card ι).choose r : ℝ) * aRK d r K := by
  rw [pyth A _ _ fun S _ S' _ h => cp_orth A d hd K S S' h]
  have hS : ∀ S ∈ powersetCard r (univ : Finset ι),
      fis (cp S K (dS d S)) (cp S K (dS d S)) = aRK d r K :=
    fun S hS => by rw [cp_self A d K S, (mem_powersetCard.1 hS).2]
  rw [sum_congr rfl hS, sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

theorem Y_orth (A : Alg ι) (d : ℕ → ℝ) (hd : d 0 = 0) (K r r' : ℕ) (h : r ≠ r') :
    fis (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S))
      (∑ S ∈ powersetCard r' (univ : Finset ι), cp S K (dS d S)) = 0 := by
  rw [A.sum_left]
  refine sum_eq_zero fun S hS => ?_
  rw [sum_right A]
  refine sum_eq_zero fun S' hS' => cp_orth A d hd K S S' ?_
  intro e
  apply h
  rw [← (mem_powersetCard.1 hS).2, ← (mem_powersetCard.1 hS').2, e]

theorem contract (A : Alg ι) (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (K : ℕ) (Y : MP ι)
    (hY : Y.IsHomogeneous K) : fis (piP (lin Uᵀ Y)) (piP (lin Uᵀ Y)) ≤ fis Y Y := by
  refine (A.piP_le _).trans ?_
  have h := A.lin_le Uᵀ 1 K Y zero_le_one (fun v => by rw [sqn_orth U hU v]; simp) hY
  simpa using h

theorem main (A : Alg ι) (W : WickS ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) (β : ℝ)
    (hd : d 0 = 0) (hU : Uᵀ * U = 1) (hβ : 0 ≤ β)
    (hb : ∀ S : Finset ι, S.card = r → betaS U S K ≤ β) :
    ∫ y, FrK d U r K y ^ 2 ∂(gaussian ι) ≤
      (Fintype.card ι).choose r * aRK d r K * min 1 ((Fintype.card ι).choose r * β) := by
  have hI : ∫ y, FrK d U r K y ^ 2 ∂(gaussian ι) = fis (FP d U r K) (FP d U r K) := by
    rw [FrK_eq W d U r K hU]
    simp_rw [sq]
    exact W.inner _ _
  rw [hI]
  have ha : 0 ≤ aRK d r K := sum_nonneg fun m _ => prod_nonneg fun i _ => sq_nonneg _
  have hC : (0 : ℝ) ≤ (Fintype.card ι).choose r := Nat.cast_nonneg _
  rw [mul_min_of_nonneg _ _ (mul_nonneg hC ha), mul_one]
  refine le_min ?_ ?_
  · have h := contract A U hU K (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S))
      (IsHomogeneous.sum _ _ K fun S _ => A.cp_hom S K (dS d S))
    unfold FP
    rw [← Y_self A d hd r K]
    exact h
  · unfold FP
    rw [map_sum, piP_sum]
    refine (tri A _ _).trans ?_
    have hS : ∀ S ∈ powersetCard r (univ : Finset ι),
        √(fis (piP (lin Uᵀ (cp S K (dS d S)))) (piP (lin Uᵀ (cp S K (dS d S))))) ≤
          √(aRK d r K * β) := by
      intro S hS
      apply Real.sqrt_le_sqrt
      have h1 := poly A U S K (cp S K (dS d S)) hU (A.cp_on S K _) (A.cp_hom S K _)
      rw [cp_self A d K S, (mem_powersetCard.1 hS).2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hb S (mem_powersetCard.1 hS).2) ha)
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (sum_le_sum hS) 2).trans
      (le_of_eq ?_)
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg ha hβ)]
    ring

theorem group (A : Alg ι) (W : WickS ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (R : Finset ℕ) (K : ℕ)
    (hd : d 0 = 0) (hU : Uᵀ * U = 1) :
    ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι) ≤ ∑ r ∈ R, (Fintype.card ι).choose r * aRK d r K := by
  have hF : ∀ y, ∑ r ∈ R, FrK d U r K y = wick (∑ r ∈ R, FP d U r K) y := by
    intro y
    rw [W.sum]
    exact sum_congr rfl fun r _ => by rw [FrK_eq W d U r K hU]
  have hI : ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι) =
      fis (∑ r ∈ R, FP d U r K) (∑ r ∈ R, FP d U r K) := by
    simp_rw [hF, sq]
    exact W.inner _ _
  rw [hI]
  have hsum : ∑ r ∈ R, FP d U r K =
      piP (lin Uᵀ (∑ r ∈ R, ∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S))) := by
    rw [map_sum, piP_sum]
    rfl
  rw [hsum]
  refine (contract A U hU K (∑ r ∈ R, ∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S))
    (IsHomogeneous.sum _ _ K fun r _ =>
      IsHomogeneous.sum _ _ K fun S _ => A.cp_hom S K (dS d S))).trans (le_of_eq ?_)
  rw [pyth A _ _ fun r _ r' _ h => Y_orth A d hd K r r' h]
  exact sum_congr rfl fun r _ => Y_self A d hd r K

end Mldsa.LawG.L2P
