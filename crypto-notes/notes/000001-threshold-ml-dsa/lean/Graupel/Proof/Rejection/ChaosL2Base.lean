import Graupel.Proof.Rejection.ChaosSpec
open Graupel.Rejection.Abstract

open MeasureTheory Matrix Finset MvPolynomial

namespace Mldsa.LawG.L2P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

theorem smul_right (A : Alg ι) (c : ℝ) (p q : MP ι) : fis p (c • q) = c * fis p q := by
  rw [A.symm, A.smul_left, A.symm]

theorem sum_right (A : Alg ι) {α : Type} (s : Finset α) (p : MP ι) (f : α → MP ι) :
    fis p (∑ a ∈ s, f a) = ∑ a ∈ s, fis p (f a) := by
  rw [A.symm, A.sum_left]
  exact sum_congr rfl fun a _ => A.symm _ _

theorem abs_fis_le (A : Alg ι) (p q : MP ι) : |fis p q| ≤ √(fis p p) * √(fis q q) := by
  rw [← Real.sqrt_mul (A.nonneg p)]
  exact Real.abs_le_sqrt (A.cs p q)

theorem pyth (A : Alg ι) {α : Type} (s : Finset α) (f : α → MP ι)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → fis (f a) (f b) = 0) :
    fis (∑ a ∈ s, f a) (∑ a ∈ s, f a) = ∑ a ∈ s, fis (f a) (f a) := by
  rw [A.sum_left]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_right A]
  exact sum_eq_single_of_mem a ha fun b hb hne => h a ha b hb hne.symm

theorem tri (A : Alg ι) {α : Type} (s : Finset α) (f : α → MP ι) :
    fis (∑ a ∈ s, f a) (∑ a ∈ s, f a) ≤ (∑ a ∈ s, √(fis (f a) (f a))) ^ 2 := by
  rw [A.sum_left, sq, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_right A, mul_sum]
  exact sum_le_sum fun b _ => (le_abs_self _).trans (abs_fis_le A _ _)

theorem piP_sum {α : Type} (s : Finset α) (f : α → MP ι) :
    piP (∑ a ∈ s, f a) = ∑ a ∈ s, piP (f a) := by
  simp only [piP, map_sum, Finset.smul_sum]
  exact Finset.sum_comm

theorem sqn_eq (v : ι → ℝ) : sqn v = v ⬝ᵥ v := by
  simp [sqn, dotProduct, sq]

theorem sqn_orth (U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) (v : ι → ℝ) : sqn (Uᵀ *ᵥ v) = sqn v := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
  rw [sqn_eq, sqn_eq, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU', one_mulVec]

theorem M_apply (U : Matrix ι ι ℝ) (ε : ι → Bool) (i j : ι) :
    (Uᵀ * dg ε * U) i j = ∑ a, sign ε a * U a i * U a j := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [dg, Matrix.mul_diagonal, transpose_apply]
  ring

noncomputable def prj (S : Finset ι) : Matrix ι ι ℝ := diagonal fun i => if i ∈ S then (1 : ℝ) else 0

theorem sqn_PMP (U : Matrix ι ι ℝ) (S : Finset ι) (ε : ι → Bool) (v : ι → ℝ) :
    sqn ((prj S * (Uᵀ * dg ε * U) * prj S) *ᵥ v) ≤ opn (WS U S ε) ^ 2 * sqn v := by
  set W := WS U S ε with hWdef
  set w : S → ℝ := fun j => v j with hw
  have hent : ∀ i j, (prj S * (Uᵀ * dg ε * U) * prj S) i j =
      (if i ∈ S then (1 : ℝ) else 0) * (Uᵀ * dg ε * U) i j * (if j ∈ S then (1 : ℝ) else 0) := by
    intro i j
    simp only [prj, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have happ : ∀ i, ((prj S * (Uᵀ * dg ε * U) * prj S) *ᵥ v) i =
      if hi : i ∈ S then (W *ᵥ w) ⟨i, hi⟩ else 0 := by
    intro i
    have hL : ((prj S * (Uᵀ * dg ε * U) * prj S) *ᵥ v) i =
        ∑ x, (if i ∈ S then (1 : ℝ) else 0) *
          ((∑ a, sign ε a * U a i * U a x) * ((if x ∈ S then (1 : ℝ) else 0) * v x)) := by
      simp only [mulVec, dotProduct, hent, M_apply]
      exact sum_congr rfl fun x _ => by ring
    rw [hL]
    by_cases hi : i ∈ S
    · rw [dif_pos hi]
      simp only [if_pos hi, one_mul]
      have h2 : ∀ x : ι, (∑ a, sign ε a * U a i * U a x) * ((if x ∈ S then (1 : ℝ) else 0) * v x) =
          if x ∈ S then (∑ a, sign ε a * U a i * U a x) * v x else 0 := by
        intro x
        split_ifs <;> ring
      simp only [h2]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_coe_sort S]
      simp only [mulVec, dotProduct, hWdef, WS, Matrix.of_apply, hw]
    · rw [dif_neg hi]
      simp only [if_neg hi, zero_mul, sum_const_zero]
  have h1 : sqn ((prj S * (Uᵀ * dg ε * U) * prj S) *ᵥ v) = ∑ x : S, ((W *ᵥ w) x) ^ 2 := by
    unfold sqn
    simp only [happ]
    calc ∑ i, (if hi : i ∈ S then (W *ᵥ w) ⟨i, hi⟩ else 0) ^ 2
        = ∑ i ∈ S, (if hi : i ∈ S then (W *ᵥ w) ⟨i, hi⟩ else 0) ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => by rw [dif_neg hi]; ring).symm
      _ = ∑ x : S, (if hi : (x : ι) ∈ S then (W *ᵥ w) ⟨x, hi⟩ else 0) ^ 2 :=
          (Finset.sum_coe_sort S _).symm
      _ = ∑ x : S, ((W *ᵥ w) x) ^ 2 := Finset.sum_congr rfl fun x _ => by rw [dif_pos x.2]
  have h2 : ∑ x : S, ((W *ᵥ w) x) ^ 2 =
      ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℝ) W (WithLp.toLp 2 w)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, toEuclideanCLM_toLp]
  have h3 : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ S)‖ ^ 2 ≤ sqn v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    unfold sqn
    calc ∑ x : S, (WithLp.toLp 2 w : EuclideanSpace ℝ S) x ^ 2 = ∑ i ∈ S, v i ^ 2 := by
          rw [← Finset.sum_coe_sort S]
      _ ≤ ∑ i, v i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => sq_nonneg _
  rw [h1, h2]
  have h4 := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := S) (𝕜 := ℝ) W)
    (WithLp.toLp 2 w)
  have h5 : 0 ≤ ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℝ) W (WithLp.toLp 2 w)‖ := norm_nonneg _
  calc ‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℝ) W (WithLp.toLp 2 w)‖ ^ 2
      ≤ (‖Matrix.toEuclideanCLM (n := S) (𝕜 := ℝ) W‖ *
          ‖(WithLp.toLp 2 w : EuclideanSpace ℝ S)‖) ^ 2 := pow_le_pow_left₀ h5 h4 2
    _ = opn W ^ 2 * ‖(WithLp.toLp 2 w : EuclideanSpace ℝ S)‖ ^ 2 := by rw [mul_pow]; rfl
    _ ≤ opn W ^ 2 * sqn v := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

end Mldsa.LawG.L2P
