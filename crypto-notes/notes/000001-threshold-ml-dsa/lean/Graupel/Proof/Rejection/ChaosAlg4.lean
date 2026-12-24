import Graupel.Proof.Rejection.ChaosAlg2
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.AlgP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma coeff_piP (p : MP ι) (m : ι →₀ ℕ) :
    (piP p).coeff m = if ∀ i, Even (m i) then p.coeff m else 0 := by
  have h1 : ∑ ε : ι → Bool, ∏ i, sign ε i ^ m i = ∏ i, (if Even (m i) then (2 : ℝ) else 0) := by
    have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset Bool))
      (fun i b => (if b = true then (1 : ℝ) else -1) ^ m i)
    rw [Fintype.piFinset_univ] at this
    rw [show (∑ ε : ι → Bool, ∏ i, sign ε i ^ m i) =
      ∑ ε : ι → Bool, ∏ i, (if ε i = true then (1 : ℝ) else -1) ^ m i from rfl, ← this]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with h
    · simp [h.neg_one_pow]
    · simp [(Nat.not_even_iff_odd.mp h).neg_one_pow]
  rw [piP, coeff_smul, coeff_sum, smul_eq_mul]
  simp only [dg, coeff_lin_diag]
  rw [← Finset.sum_mul, h1]
  split_ifs with h
  · simp only [h, if_true, Finset.prod_const, Finset.card_univ]
    field_simp
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi])]; simp

lemma piP_support (p : MP ι) : (piP p).support ⊆ p.support := by
  intro m hm
  have := mem_support_iff.mp hm
  rw [coeff_piP] at this
  split_ifs at this
  · exact mem_support_iff.mpr this
  · exact absurd rfl this

lemma piP_hom (K : ℕ) (p : MP ι) (hp : p.IsHomogeneous K) : (piP p).IsHomogeneous K :=
  fun _ hm => hp (mem_support_iff.mp (piP_support p (mem_support_iff.mpr hm)))

lemma piP_sq (p : MP ι) : fis (piP p) (piP p) = fis p (piP p) := by
  rw [eq_sum _ _ _ (piP_support p), fis]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_piP]; split_ifs <;> simp

lemma piP_le (p : MP ι) : fis (piP p) (piP p) ≤ fis p p := by
  rw [piP_sq, fis, fis]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [coeff_piP]; split_ifs
  · exact le_rfl
  · rw [mul_zero, mul_assoc]; exact mul_nonneg (mfac_pos m).le (mul_self_nonneg _)

lemma coeff_cp (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) (m : ι →₀ ℕ) :
    (cp S K a).coeff m = if (⇑m) ∈ piAntidiag S K then a m / √(mfac m) else 0 := by
  rw [cp, coeff_sum]
  simp only [coeff_monomial, Equiv.symm_apply_eq]
  rw [Finset.sum_ite_eq']
  rfl

lemma mem_of_cp {S : Finset ι} {K : ℕ} {a : (ι → ℕ) → ℝ} {m : ι →₀ ℕ}
    (h : (cp S K a).coeff m ≠ 0) : (⇑m) ∈ piAntidiag S K := by
  rw [coeff_cp] at h
  by_contra h2; exact h (if_neg h2)

lemma deg_eq (m : ι →₀ ℕ) : Finsupp.weight (1 : ι → ℕ) m = ∑ i, m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp

lemma sum_S {S : Finset ι} {m : ι → ℕ} (h : ∀ i, m i ≠ 0 → i ∈ S) : ∑ i ∈ S, m i = ∑ i, m i :=
  Finset.sum_subset (subset_univ _) fun i _ hi => by by_contra h2; exact hi (h i h2)

lemma cp_hom (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : (cp S K a).IsHomogeneous K := by
  intro m hm
  have h := mem_piAntidiag.mp (mem_of_cp hm)
  rw [deg_eq, ← sum_S h.2]; exact h.1

lemma cp_on (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : On S (cp S K a) := by
  intro m hm i hi
  have h := mem_piAntidiag.mp (mem_of_cp (mem_support_iff.mp hm))
  by_contra h2; exact hi (h.2 i h2)

lemma fis_cp (S S' : Finset ι) (K : ℕ) (a a' : (ι → ℕ) → ℝ) :
    fis (cp S K a) (cp S' K a') = ∑ m ∈ piAntidiag S K ∩ piAntidiag S' K, a m * a' m := by
  conv_lhs => rw [cp, sum_left]
  rw [← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [fis_monomial, coeff_cp]
  have h1 : mfac (Finsupp.equivFunOnFinite.symm m) = ∏ i, ((m i)! : ℝ) := rfl
  have h2 : (⇑(Finsupp.equivFunOnFinite.symm m) : ι → ℕ) = m := rfl
  have h3 := mfac_pos (Finsupp.equivFunOnFinite.symm m)
  rw [h2, ← h1]
  split_ifs
  · have h4 := Real.mul_self_sqrt h3.le
    have h5 := Real.sqrt_pos.mpr h3
    set r := √(mfac (Finsupp.equivFunOnFinite.symm m))
    rw [← h4]; field_simp
  · simp

lemma cp_oc (S : Finset ι) (K : ℕ) (p : MP ι) (hS : On S p) (hp : p.IsHomogeneous K) :
    cp S K (oc p) = p := by
  ext m
  rw [coeff_cp]
  split_ifs with h
  · have h5 := Real.sqrt_pos.mpr (mfac_pos m)
    have : oc p m = p.coeff m * √(mfac m) := by simp [oc, mfac]
    rw [this]; field_simp
  · by_contra h2
    have h3 : p.coeff m ≠ 0 := fun h4 => h2 h4.symm
    have h4 : ∀ i, m i ≠ 0 → i ∈ S := fun i hi => by
      by_contra h5; exact hi (hS m (mem_support_iff.mpr h3) i h5)
    refine h (mem_piAntidiag.mpr ⟨?_, h4⟩)
    rw [sum_S h4, ← deg_eq]; exact hp h3

end Mldsa.LawG.AlgP
