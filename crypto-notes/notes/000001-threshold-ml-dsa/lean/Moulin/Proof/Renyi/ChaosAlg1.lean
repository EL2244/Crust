import Moulin.Proof.Renyi.ChaosSpec

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.AlgP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma mfac_pos (m : ι →₀ ℕ) : 0 < mfac m :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _

lemma eq_sum (p q : MP ι) (s : Finset (ι →₀ ℕ)) (hs : p.support ⊆ s) :
    fis p q = ∑ m ∈ s, mfac m * p.coeff m * q.coeff m := by
  unfold fis
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]; ring

lemma symm (p q : MP ι) : fis p q = fis q p := by
  rw [eq_sum p q (p.support ∪ q.support) subset_union_left,
    eq_sum q p (p.support ∪ q.support) subset_union_right]
  exact Finset.sum_congr rfl fun m _ => by ring

lemma add_right (q p p' : MP ι) : fis q (p + p') = fis q p + fis q p' := by
  unfold fis
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [MvPolynomial.coeff_add]; ring

lemma smul_right (c : ℝ) (q p : MP ι) : fis q (c • p) = c * fis q p := by
  unfold fis
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_smul, smul_eq_mul]; ring

lemma zero_right (q : MP ι) : fis q 0 = 0 := by simp [fis]

lemma sum_right {α : Type} (s : Finset α) (f : α → MP ι) (q : MP ι) :
    fis q (∑ a ∈ s, f a) = ∑ a ∈ s, fis q (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_right, ih]

lemma add_left (p p' q : MP ι) : fis (p + p') q = fis p q + fis p' q := by
  rw [symm, add_right, symm q p, symm q p']

lemma smul_left (c : ℝ) (p q : MP ι) : fis (c • p) q = c * fis p q := by
  rw [symm, smul_right, symm]

lemma sum_left {α : Type} (s : Finset α) (f : α → MP ι) (q : MP ι) :
    fis (∑ a ∈ s, f a) q = ∑ a ∈ s, fis (f a) q := by
  rw [symm, sum_right]; exact Finset.sum_congr rfl fun a _ => symm _ _

lemma nonneg (p : MP ι) : 0 ≤ fis p p :=
  Finset.sum_nonneg fun m _ => by
    rw [mul_assoc]; exact mul_nonneg (mfac_pos m).le (mul_self_nonneg _)

lemma cs (p q : MP ι) : fis p q ^ 2 ≤ fis p p * fis q q := by
  rw [eq_sum p q (p.support ∪ q.support) subset_union_left,
    eq_sum p p (p.support ∪ q.support) subset_union_left,
    eq_sum q q (p.support ∪ q.support) subset_union_right]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun m _ => ?_) (fun m _ => ?_) fun m _ => by ring
  · rw [mul_assoc]; exact mul_nonneg (mfac_pos m).le (mul_self_nonneg _)
  · rw [mul_assoc]; exact mul_nonneg (mfac_pos m).le (mul_self_nonneg _)

lemma fis_monomial (m : ι →₀ ℕ) (a : ℝ) (q : MP ι) :
    fis (monomial m a) q = mfac m * a * q.coeff m := by
  rw [eq_sum _ _ {m} support_monomial_subset]; simp

lemma mfac_add_single (m : ι →₀ ℕ) (i : ι) :
    mfac (m + Finsupp.single i 1) = (m i + 1 : ℝ) * mfac m := by
  unfold mfac
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ (fun j => ((m j)! : ℝ)) (mem_univ i)]
  have : ∏ j ∈ univ.erase i, (((m + Finsupp.single i 1 : ι →₀ ℕ) j)! : ℝ) = ∏ j ∈ univ.erase i, ((m j)! : ℝ) :=
    Finset.prod_congr rfl fun j hj => by
      have := (Finset.mem_erase.mp hj).1
      simp [Finsupp.single_apply, this.symm]
  rw [this]
  simp [Nat.factorial_succ]; ring

lemma coeff_pderiv' (i : ι) (m : ι →₀ ℕ) (q : MP ι) :
    (pderiv i q).coeff m = q.coeff (m + Finsupp.single i 1) * (m i + 1) :=
  MvPolynomial.coeff_pderiv q m

lemma X_mul (i : ι) (p q : MP ι) : fis (X i * p) q = fis p (pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [mul_add, add_left, add_left, hp, hp']
  | monomial m a =>
    have : (X i * monomial m a : MP ι) = monomial (m + Finsupp.single i 1) a := by
      rw [X, monomial_mul, one_mul, add_comm]
    rw [this, fis_monomial, fis_monomial, coeff_pderiv', mfac_add_single]; ring

lemma euler (K : ℕ) (p q : MP ι) (hp : p.IsHomogeneous K) :
    (K : ℝ) * fis p q = ∑ i, fis (pderiv i p) (pderiv i q) := by
  have h := hp.sum_X_mul_pderiv
  rw [← smul_left, Nat.cast_smul_eq_nsmul, ← h, sum_left]
  exact Finset.sum_congr rfl fun i _ => X_mul _ _ _

lemma orth_deg (K K' : ℕ) (p q : MP ι) (hp : p.IsHomogeneous K) (hq : q.IsHomogeneous K')
    (h : K ≠ K') : fis p q = 0 := by
  unfold fis
  refine Finset.sum_eq_zero fun m hm => ?_
  have h1 := hp (mem_support_iff.mp hm)
  by_cases h2 : q.coeff m = 0
  · rw [h2, mul_zero]
  · exact absurd (h1.symm.trans (hq h2)) h

end Moulin.Proof.Renyi.AlgP
