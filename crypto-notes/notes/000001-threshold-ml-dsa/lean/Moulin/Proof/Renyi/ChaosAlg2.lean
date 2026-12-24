import Moulin.Proof.Renyi.ChaosAlg1

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.AlgP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma lin_X (A : Matrix ι ι ℝ) (i : ι) : lin A (X i) = ∑ j, A i j • (X j : MP ι) := by
  simp [lin, smul_eq_C_mul]

lemma lin_C (A : Matrix ι ι ℝ) (a : ℝ) : lin A (C a) = C a := by simp [lin]

lemma dv_apply (u : ι → ℝ) (p : MP ι) : dv u p = ∑ i, u i • pderiv i p := by
  simp [dv, LinearMap.sum_apply]

lemma lin_lin (A B : Matrix ι ι ℝ) (p : MP ι) : lin A (lin B p) = lin (B * A) p := by
  have : (lin A).comp (lin B) = lin (B * A) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, lin_X, map_sum, map_smul, Matrix.mul_apply, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  exact DFunLike.congr_fun this p

lemma lin_one (p : MP ι) : lin 1 p = p := by
  have : lin (1 : Matrix ι ι ℝ) = AlgHom.id ℝ _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [lin_X, Matrix.one_apply]
  rw [this]; rfl

lemma lin_hom (A : Matrix ι ι ℝ) (K : ℕ) (p : MP ι) (hp : p.IsHomogeneous K) :
    (lin A p).IsHomogeneous K := by
  have := hp.aeval (fun i => ∑ j, C (A i j) * (X j : MP ι)) (n := 1) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (isHomogeneous_C ι (A i j)).mul (isHomogeneous_X ℝ j)
  simpa [lin] using this

lemma pderiv_lin (A : Matrix ι ι ℝ) (j : ι) (p : MP ι) :
    pderiv j (lin A p) = ∑ i, A i j • lin A (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lin_C]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have h1 : pderiv j (lin A (X k)) = C (A k j) := by
      rw [lin_X]; simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]
    have h2 : ∀ i, A i j • lin A (pderiv i (p * X k)) =
        (if i = k then A k j • lin A p else 0) + lin A (X k) * (A i j • lin A (pderiv i p)) := by
      intro i
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      by_cases h : i = k
      · subst h; simp
      · simp [h, Pi.single_apply, Ne.symm h]
    rw [map_mul, Derivation.leibniz, h1, hp, Finset.sum_congr rfl fun i _ => h2 i,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [smul_eq_C_mul, mul_comm]

lemma dv_lin (A : Matrix ι ι ℝ) (u : ι → ℝ) (p : MP ι) :
    dv u (lin A p) = lin A (dv (A *ᵥ u) p) := by
  simp only [dv_apply, pderiv_lin, map_sum, map_smul, Finset.smul_sum, smul_smul, Matrix.mulVec,
    dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

lemma dv_single (i : ι) (p : MP ι) : dv (Pi.single i 1) p = pderiv i p := by
  simp [dv_apply, Pi.single_apply]

lemma pderiv_comm' (i j : ι) (p : MP ι) : pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  simp only [coeff_pderiv']
  by_cases h : i = j
  · subst h; rfl
  · rw [add_right_comm]
    simp [h, Ne.symm h]; ring

lemma dv_comm (u u' : ι → ℝ) (p : MP ι) : dv u (dv u' p) = dv u' (dv u p) := by
  simp only [dv_apply, map_sum, Derivation.map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm, pderiv_comm']

lemma hom_smul {K : ℕ} {p : MP ι} (c : ℝ) (hp : p.IsHomogeneous K) : (c • p).IsHomogeneous K := by
  rw [smul_eq_C_mul]; simpa using (isHomogeneous_C ι c).mul hp

lemma dv_hom (u : ι → ℝ) (K : ℕ) (p : MP ι) (hp : p.IsHomogeneous K) :
    (dv u p).IsHomogeneous (K - 1) := by
  rw [dv_apply]
  exact IsHomogeneous.sum _ _ _ fun i _ => hom_smul _ hp.pderiv

lemma pderiv_hom_zero (i : ι) (p : MP ι) (hp : p.IsHomogeneous 0) : pderiv i p = 0 := by
  have h : p.totalDegree = 0 := Nat.le_zero.mp hp.totalDegree_le
  rw [totalDegree_eq_zero_iff_eq_C.mp h]; simp

lemma dv_hom_zero (u : ι → ℝ) (p : MP ι) (hp : p.IsHomogeneous 0) : dv u p = 0 := by
  simp [dv_apply, pderiv_hom_zero _ _ hp]

lemma pderiv_on (S : Finset ι) (j : ι) (p : MP ι) (hp : On S p) : On S (pderiv j p) := by
  intro m hm i hi
  have h1 := mem_support_iff.mp hm
  rw [coeff_pderiv'] at h1
  have h2 := hp _ (mem_support_iff.mpr (left_ne_zero_of_mul h1)) i hi
  simp only [Finsupp.add_apply] at h2
  omega

lemma pderiv_off (S : Finset ι) (j : ι) (hj : j ∉ S) (p : MP ι) (hp : On S p) : pderiv j p = 0 := by
  ext m
  rw [coeff_pderiv', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases h : p.coeff (m + Finsupp.single j 1) = 0
  · rw [h, zero_mul]
  · have h2 := hp _ (mem_support_iff.mpr h) j hj
    simp at h2

lemma dv_on (u : ι → ℝ) (S : Finset ι) (p : MP ι) (hp : On S p) : On S (dv u p) := by
  intro m hm i hi
  have h1 := mem_support_iff.mp hm
  rw [dv_apply, coeff_sum] at h1
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [coeff_smul, smul_eq_mul] at hj
  exact pderiv_on S j p hp m (mem_support_iff.mpr (right_ne_zero_of_mul hj)) i hi

lemma coeff_zero_lin (A : Matrix ι ι ℝ) (q : MP ι) : (lin A q).coeff 0 = q.coeff 0 := by
  change constantCoeff (lin A q) = constantCoeff q
  induction q using MvPolynomial.induction_on with
  | C a => rw [lin_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp [lin_X]

lemma lin_adj (A : Matrix ι ι ℝ) (p q : MP ι) : fis (lin A p) q = fis p (lin Aᵀ q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    rw [lin_C, C_apply, fis_monomial, fis_monomial, coeff_zero_lin]
  | add p p' hp hp' => rw [map_add, add_left, add_left, hp, hp']
  | mul_X p k hp =>
    rw [map_mul, lin_X, Finset.mul_sum, sum_left, mul_comm p, X_mul, pderiv_lin, sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_left, smul_right, mul_comm (lin A p), X_mul, hp, Matrix.transpose_apply]

lemma coeff_lin_diag (w : ι → ℝ) (p : MP ι) (m : ι →₀ ℕ) :
    (lin (diagonal w) p).coeff m = (∏ i, w i ^ m i) * p.coeff m := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial n a =>
    have hX : ∀ i, (∑ j, C (diagonal w i j) * (X j : MP ι)) = C (w i) * X i := by
      intro i
      rw [Finset.sum_eq_single i] <;> simp +contextual [Matrix.diagonal_apply, eq_comm]
    have : lin (diagonal w) (monomial n a) = (∏ i, w i ^ n i) • monomial n a := by
      rw [lin, aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
        Finsupp.prod_fintype _ _ (by simp)]
      simp only [hX, mul_pow, Finset.prod_mul_distrib, smul_eq_C_mul, map_prod, map_pow,
        algebraMap_eq]
      ring
    rw [this, coeff_smul, smul_eq_mul, coeff_monomial]
    split_ifs with h
    · rw [h]
    · simp

lemma lin_proj (S : Finset ι) (p : MP ι) (hp : On S p) :
    lin (diagonal fun i => if i ∈ S then (1 : ℝ) else 0) p = p := by
  ext m
  rw [coeff_lin_diag]
  by_cases h : p.coeff m = 0
  · simp [h]
  · rw [Finset.prod_eq_one, one_mul]
    intro i _
    by_cases hi : i ∈ S
    · simp [hi]
    · simp [hp m (mem_support_iff.mpr h) i hi]

end Moulin.Proof.Renyi.AlgP
