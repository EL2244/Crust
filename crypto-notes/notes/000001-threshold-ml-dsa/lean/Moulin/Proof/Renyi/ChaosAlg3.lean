import Moulin.Proof.Renyi.ChaosAlg2

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.AlgP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma sqn_nonneg (v : ι → ℝ) : 0 ≤ sqn v := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma fis_comb (f : ι → MP ι) (w : ι → ℝ) :
    fis (∑ j, w j • f j) (∑ j, w j • f j) =
      ∑ m ∈ univ.biUnion (fun j => (f j).support), mfac m * (∑ j, w j * (f j).coeff m) ^ 2 := by
  rw [eq_sum _ _ (univ.biUnion fun j => (f j).support)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [coeff_sum, coeff_smul, smul_eq_mul]; ring
  · intro m hm
    have h1 := mem_support_iff.mp hm
    rw [coeff_sum] at h1
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [coeff_smul, smul_eq_mul] at hj
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_support_iff.mpr (right_ne_zero_of_mul hj)⟩

lemma sum_fis (f : ι → MP ι) :
    ∑ j, fis (f j) (f j) =
      ∑ m ∈ univ.biUnion (fun j => (f j).support), mfac m * sqn (fun j => (f j).coeff m) := by
  rw [Finset.sum_congr rfl fun j _ => eq_sum (f j) (f j) (univ.biUnion fun j => (f j).support)
    (subset_biUnion_of_mem (fun j => (f j).support) (mem_univ j)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [sqn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma comb_le (f : ι → MP ι) (M : Matrix ι ι ℝ) (t : ℝ) (hM : ∀ w, sqn (M *ᵥ w) ≤ t * sqn w) :
    ∑ i, fis (∑ j, M i j • f j) (∑ j, M i j • f j) ≤ t * ∑ j, fis (f j) (f j) := by
  simp only [fis_comb]
  rw [sum_fis, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hM fun j => (f j).coeff m) (mfac_pos m).le

lemma transpose_le (A : Matrix ι ι ℝ) (t : ℝ) (ht : 0 ≤ t) (hA : ∀ v, sqn (A *ᵥ v) ≤ t * sqn v)
    (w : ι → ℝ) : sqn (Aᵀ *ᵥ w) ≤ t * sqn w := by
  set x := Aᵀ *ᵥ w with hx
  have h1 : sqn x = ∑ i, w i * (A *ᵥ x) i := by
    have : sqn x = x ⬝ᵥ x := Finset.sum_congr rfl fun i _ => sq _
    rw [this]
    conv_lhs => rw [hx, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hx]
    rfl
  have h2 : sqn x ^ 2 ≤ sqn w * (t * sqn x) := by
    calc sqn x ^ 2 = (∑ i, w i * (A *ᵥ x) i) ^ 2 := by rw [← h1]
      _ ≤ sqn w * sqn (A *ᵥ x) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA x) (sqn_nonneg _)
  rcases (sqn_nonneg x).eq_or_lt with h | h
  · rw [← h]; exact mul_nonneg ht (sqn_nonneg _)
  · nlinarith

lemma lin_le (A : Matrix ι ι ℝ) (s : ℝ) (K : ℕ) (p : MP ι) (_hs : 0 ≤ s)
    (hA : ∀ v, sqn (A *ᵥ v) ≤ s ^ 2 * sqn v) (hp : p.IsHomogeneous K) :
    fis (lin A p) (lin A p) ≤ s ^ (2 * K) * fis p p := by
  induction K generalizing p with
  | zero =>
    have h : p.totalDegree = 0 := Nat.le_zero.mp hp.totalDegree_le
    rw [totalDegree_eq_zero_iff_eq_C.mp h, lin_C]; simp
  | succ K ih =>
    have hK : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hK
    rw [euler _ _ _ (lin_hom A _ p hp), mul_left_comm, euler _ _ _ hp]
    have h1 : ∀ j, pderiv j (lin A p) = lin A (∑ i, Aᵀ j i • pderiv i p) := by
      intro j; rw [pderiv_lin]; simp
    have h2 : ∀ j, (∑ i, Aᵀ j i • pderiv i p).IsHomogeneous K := fun j =>
      IsHomogeneous.sum _ _ _ fun i _ => hom_smul _ (by simpa using hp.pderiv (i := i))
    calc ∑ j, fis (pderiv j (lin A p)) (pderiv j (lin A p))
        ≤ ∑ j, s ^ (2 * K) * fis (∑ i, Aᵀ j i • pderiv i p) (∑ i, Aᵀ j i • pderiv i p) :=
          Finset.sum_le_sum fun j _ => by rw [h1]; exact ih _ (h2 j)
      _ ≤ s ^ (2 * K) * (s ^ 2 * ∑ i, fis (pderiv i p) (pderiv i p)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (comb_le _ _ _ (transpose_le A _ (sq_nonneg s) hA)) (by rw [pow_mul]; positivity)
      _ = _ := by ring

lemma dv_le (u : ι → ℝ) (S : Finset ι) (K : ℕ) (p : MP ι) (hS : On S p) (hp : p.IsHomogeneous K) :
    fis (dv u p) (dv u p) ≤ (∑ i ∈ S, u i ^ 2) * K * fis p p := by
  have h1 : dv u p = ∑ j, (if j ∈ S then u j else 0) • pderiv j p := by
    rw [dv_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rfl
    · simp [pderiv_off S j h p hS]
  have h2 : ∑ j, (if j ∈ S then u j else 0) ^ 2 = ∑ i ∈ S, u i ^ 2 := by
    simp [ite_pow, Finset.sum_ite_mem]
  rw [mul_assoc, euler _ _ _ hp, h1, fis_comb, sum_fis, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mul_left_comm, ← h2]
  exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (mfac_pos m).le

lemma sum_rows (U : Matrix ι ι ℝ) (K : ℕ) (p : MP ι) (hU : Uᵀ * U = 1) (hp : p.IsHomogeneous K) :
    ∑ a, fis (dv (U a) p) (dv (U a) p) = K * fis p p := by
  rw [euler _ _ _ hp]
  simp only [dv_apply, fis_comb]
  rw [sum_fis, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  set w : ι → ℝ := fun j => (pderiv j p).coeff m
  have h1 : ∀ x : ι → ℝ, sqn x = x ⬝ᵥ x := fun x => Finset.sum_congr rfl fun i _ => sq _
  change sqn (U *ᵥ w) = sqn w
  rw [h1, h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

end Moulin.Proof.Renyi.AlgP
