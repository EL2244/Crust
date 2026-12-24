import Graupel.Proof.Rejection.ChaosSpec
import Graupel.Proof.Rejection.HermAlg
import Graupel.Proof.Rejection.HermOrth
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Wick

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def wv (x : ι → ℝ) (m : ι →₀ ℕ) : ℝ := ∏ i, He' (m i) (x i)

lemma wick_eq (p : MP ι) (x : ι → ℝ) : wick p x = ∑ m ∈ p.support, p.coeff m * wv x m := rfl

lemma wick_eq_of_subset (p : MP ι) (s : Finset (ι →₀ ℕ)) (hs : p.support ⊆ s) (x : ι → ℝ) :
    wick p x = ∑ m ∈ s, p.coeff m * wv x m := by
  rw [wick_eq]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, zero_mul]

lemma wick_zero (x : ι → ℝ) : wick (0 : MP ι) x = 0 := by
  simp [wick]

lemma wick_add (p q : MP ι) (x : ι → ℝ) : wick (p + q) x = wick p x + wick q x := by
  classical
  rw [wick_eq_of_subset (p + q) _ support_add,
    wick_eq_of_subset p (p.support ∪ q.support) subset_union_left,
    wick_eq_of_subset q (p.support ∪ q.support) subset_union_right, ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add, add_mul]

lemma wick_smul (c : ℝ) (p : MP ι) (x : ι → ℝ) : wick (c • p) x = c * wick p x := by
  rw [wick_eq_of_subset (c • p) p.support support_smul, wick_eq, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [coeff_smul, smul_eq_mul, mul_assoc]

lemma wick_neg (p : MP ι) (x : ι → ℝ) : wick (-p) x = -wick p x := by
  have h := wick_smul (-1) p x
  rw [neg_one_smul] at h
  rw [h, neg_one_mul]

lemma wick_sub (p q : MP ι) (x : ι → ℝ) : wick (p - q) x = wick p x - wick q x := by
  rw [sub_eq_add_neg, wick_add, wick_neg, sub_eq_add_neg]

lemma wick_sum {α : Type} (s : Finset α) (f : α → MP ι) (x : ι → ℝ) :
    wick (∑ a ∈ s, f a) x = ∑ a ∈ s, wick (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wick_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, wick_add, ih]

lemma wick_monomial (n : ι →₀ ℕ) (a : ℝ) (x : ι → ℝ) : wick (monomial n a) x = a * wv x n := by
  classical
  rw [wick_eq_of_subset _ {n} support_monomial_subset, sum_singleton, coeff_monomial, if_pos rfl]

lemma wv_zero (x : ι → ℝ) : wv x 0 = 1 := by simp [wv, He_zero']

lemma wick_C (a : ℝ) (x : ι → ℝ) : wick (C a : MP ι) x = a := by
  rw [C_apply, wick_monomial, wv_zero, mul_one]

lemma wv_single_add (x : ι → ℝ) (i : ι) (m : ι →₀ ℕ) :
    wv x (Finsupp.single i 1 + m) = x i * wv x m - (m i : ℝ) * wv x (m - Finsupp.single i 1) := by
  unfold wv
  rw [← mul_prod_erase univ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => He' (m j) (x j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => He' ((m - Finsupp.single i 1 : ι →₀ ℕ) j) (x j)) (mem_univ i)]
  have e1 : ∏ j ∈ univ.erase i, He' ((Finsupp.single i 1 + m : ι →₀ ℕ) j) (x j) =
      ∏ j ∈ univ.erase i, He' (m j) (x j) :=
    prod_congr rfl fun j hj => by
      have hji : j ≠ i := ne_of_mem_erase hj
      simp [Finsupp.single_apply, hji, hji.symm]
  have e2 : ∏ j ∈ univ.erase i, He' ((m - Finsupp.single i 1 : ι →₀ ℕ) j) (x j) =
      ∏ j ∈ univ.erase i, He' (m j) (x j) :=
    prod_congr rfl fun j hj => by
      have hji : j ≠ i := ne_of_mem_erase hj
      simp [Finsupp.single_apply, hji, hji.symm]
  rw [e1, e2]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
  rw [add_comm 1 (m i), He_succ']
  ring

theorem wick_X_mul (i : ι) (q : MP ι) (x : ι → ℝ) :
    wick (X i * q) x = x i * wick q x - wick (pderiv i q) x := by
  classical
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [mul_sum, map_sum, wick_sum, wick_sum, wick_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [← pow_one (X i), ← monomial_single_add, pderiv_monomial, wick_monomial, wick_monomial,
    wick_monomial, wv_single_add]
  ring

lemma sum_single_add (i : ι) (m : ι →₀ ℕ) :
    ∑ j, ((Finsupp.single i 1 + m : ι →₀ ℕ) j) = 1 + ∑ j, m j := by
  simp only [Finsupp.add_apply, sum_add_distrib]
  congr 1
  simp [Finsupp.single_apply]

theorem induction_X_pderiv (P : MP ι → Prop) (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p + q))
    (hC : ∀ a, P (C a)) (hX : ∀ i q, P q → P (pderiv i q) → P (X i * q)) : ∀ p, P p := by
  classical
  have hmono : ∀ (n : ℕ) (m : ι →₀ ℕ) (a : ℝ), ∑ j, m j ≤ n → P (monomial m a) := by
    intro n
    induction n with
    | zero =>
      intro m a hm
      have hz : m = 0 := by
        ext j
        have := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hm)) j (mem_univ j)
        simpa using this
      subst hz
      rw [← C_apply]
      exact hC a
    | succ n ih =>
      intro m a hm
      by_cases hz : m = 0
      · subst hz
        rw [← C_apply]
        exact hC a
      · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
          by_contra h
          push_neg at h
          exact hz (Finsupp.ext h)
        have hle : Finsupp.single i 1 ≤ m := by
          rw [Finsupp.single_le_iff]
          omega
        set m' := m - Finsupp.single i 1 with hm'
        have hm_eq : m = Finsupp.single i 1 + m' := (add_tsub_cancel_of_le hle).symm
        have hdeg : ∑ j, m' j ≤ n := by
          have := sum_single_add i m'
          rw [← hm_eq] at this
          omega
        rw [hm_eq, monomial_single_add, pow_one]
        refine hX i _ (ih m' a hdeg) ?_
        rw [pderiv_monomial]
        refine ih _ _ (le_trans (sum_le_sum fun j _ => ?_) hdeg)
        simp only [Finsupp.tsub_apply]
        omega
  intro p
  rw [p.as_sum]
  exact Finset.sum_induction _ P hadd h0 fun m _ => hmono _ m _ le_rfl

lemma He_cont (k : ℕ) : Continuous (He' k) := by
  have : He' k = fun x => (Hp k).eval x := funext (He_eq_eval k)
  rw [this]
  exact (Hp k).continuous

theorem wick_cont (p : MP ι) : Continuous (wick p) := by
  show Continuous fun x : ι → ℝ => ∑ m ∈ p.support, p.coeff m * ∏ i, He' (m i) (x i)
  exact continuous_finset_sum _ fun m _ => continuous_const.mul
    (continuous_finset_prod _ fun i _ => (He_cont _).comp (continuous_apply i))

lemma memLp_mul_all {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : ∀ r : ℝ≥0, MemLp f r μ) (hg : ∀ r : ℝ≥0, MemLp g r μ) :
    ∀ r : ℝ≥0, MemLp (fun x => f x * g x) r μ := by
  intro r
  have h1 := hf (2 * r)
  have h2 := hg (2 * r)
  have : ENNReal.HolderTriple ((2 * r : ℝ≥0) : ℝ≥0∞) ((2 * r : ℝ≥0) : ℝ≥0∞) (r : ℝ≥0∞) := ⟨by
    push_cast
    rw [ENNReal.mul_inv (by simp) (by simp), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]⟩
  have h3 : MemLp (f * g) (r : ℝ≥0∞) μ := h1.mul h2
  exact h3

lemma memLp_prod_all {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i (r : ℝ≥0), MemLp (f i) r μ) :
    ∀ r : ℝ≥0, MemLp (fun x => ∏ i ∈ s, f i x) r μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r; simpa using memLp_const (1 : ℝ)
  | insert j s hj ih =>
    intro r
    have := memLp_mul_all (hf j) ih r
    convert this using 1
    funext x
    rw [prod_insert hj]

lemma coord_memLp (k : ℕ) (i : ι) (r : ℝ≥0) : MemLp (fun x : ι → ℝ => He' k (x i)) r (gaussian ι) := by
  unfold gaussian
  exact (herm_hmem k r).1.comp_measurePreserving (measurePreserving_eval (fun _ : ι => gaussian₁) i)

lemma wv_memLp (m : ι →₀ ℕ) (r : ℝ≥0) : MemLp (fun x => wv x m) r (gaussian ι) := by
  unfold wv
  exact memLp_prod_all univ (fun i (x : ι → ℝ) => He' (m i) (x i)) (fun i r => coord_memLp (m i) i r) r

theorem wick_memLp (p : MP ι) (r : ℝ≥0) : MemLp (wick p) r (gaussian ι) := by
  show MemLp (fun x => ∑ m ∈ p.support, p.coeff m * wv x m) r (gaussian ι)
  exact memLp_finsetSum _ fun m _ => (wv_memLp m r).const_mul _

lemma integral_wv_mul (m n : ι →₀ ℕ) :
    ∫ x, wv x m * wv x n ∂(gaussian ι) = if m = n then mfac m else 0 := by
  have e : ∀ x : ι → ℝ, wv x m * wv x n = ∏ i, (He' (m i) (x i) * He' (n i) (x i)) := fun x => by
    unfold wv
    rw [prod_mul_distrib]
  simp_rw [e]
  have hF := integral_fintype_prod_eq_prod (μ := fun _ : ι => gaussian₁)
    (fun i (t : ℝ) => He' (m i) t * He' (n i) t)
  unfold gaussian
  rw [hF]
  simp_rw [integral_He_He]
  split_ifs with h
  · subst h
    simp [mfac]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ n i := by
      by_contra hc
      push_neg at hc
      exact h (Finsupp.ext hc)
    exact prod_eq_zero (mem_univ i) (if_neg hi)

lemma wv_mul_integrable (m n : ι →₀ ℕ) : Integrable (fun x => wv x m * wv x n) (gaussian ι) := by
  have h := memLp_mul_all (wv_memLp m) (wv_memLp n) 1
  exact memLp_one_iff_integrable.mp (by simpa using h)

theorem wick_inner (p q : MP ι) : ∫ x, wick p x * wick q x ∂(gaussian ι) = fis p q := by
  classical
  have e : ∀ x, wick p x * wick q x = ∑ m ∈ p.support, ∑ n ∈ q.support,
      (p.coeff m * q.coeff n) * (wv x m * wv x n) := fun x => by
    rw [wick_eq, wick_eq, sum_mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun m _ =>
    integrable_finsetSum _ fun n _ => (wv_mul_integrable m n).const_mul _]
  have e2 : ∀ m : ι →₀ ℕ, ∫ x, ∑ n ∈ q.support, (p.coeff m * q.coeff n) * (wv x m * wv x n) ∂(gaussian ι)
      = ∑ n ∈ q.support, (p.coeff m * q.coeff n) * (if m = n then mfac m else 0) := fun m => by
    rw [integral_finsetSum _ fun n _ => (wv_mul_integrable m n).const_mul _]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, integral_wv_mul]
  simp_rw [e2]
  unfold fis
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq]
  split_ifs with h
  · ring
  · rw [notMem_support_iff.mp h]
    ring

end Mldsa.LawG.Wick
