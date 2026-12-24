import Mathlib
/-! Sudan's interpolation lemma at agreement t with t^2 > 2k|P|. -/
open Finset Polynomial
namespace SudanListDecoding
variable {F : Type*} [Field F]

def idx (k t : ℕ) : Finset (Σ _ : ℕ, ℕ) := (range t).sigma fun s => range (s / k + 1)

theorem idx_card (k t : ℕ) (hk : 0 < k) : t ^ 2 ≤ 2 * k * (idx k t).card := by
  simp only [idx, card_sigma, card_range]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    have := Nat.lt_mul_div_succ t hk
    nlinarith

theorem sudan (P : Finset (F × F)) (k t : ℕ) (hk : 0 < k) (ht : 2 * k * P.card < t ^ 2) :
    ∃ Q : F[X][X], Q ≠ 0 ∧ Q.natDegree ≤ t / k ∧
      ∀ f : F[X], f.natDegree ≤ k → ∀ B : Finset F, t ≤ B.card →
        (∀ a ∈ B, (a, f.eval a) ∈ P) → Q.eval f = 0 := by
  classical
  have hc : P.card < (idx k t).card :=
    lt_of_mul_lt_mul_left (lt_of_lt_of_le ht (idx_card k t hk)) (Nat.zero_le _)
  have t0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at ht
    · exact h
  have mem : ∀ x : idx k t, x.1.1 < t ∧ k * x.1.2 ≤ x.1.1 := by
    intro x
    have := mem_sigma.1 x.2
    simp only [mem_range] at this
    exact ⟨this.1, (Nat.mul_le_mul_left k (Nat.lt_succ_iff.1 this.2)).trans (Nat.mul_div_le _ _)⟩
  let v : idx k t → P → F := fun x p => p.1.1 ^ (x.1.1 - k * x.1.2) * p.1.2 ^ x.1.2
  have hdep : ¬ LinearIndependent F v := fun h => by
    have := h.fintype_card_le_finrank
    simp at this; omega
  obtain ⟨g, hg, x0, hx0⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨∑ x : idx k t, monomial x.1.2 (monomial (x.1.1 - k * x.1.2) (g x)), ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun Q : F[X][X] => (Q.coeff x0.1.2).coeff (x0.1.1 - k * x0.1.2)) h
    simp only [finset_sum_coeff, coeff_zero] at this
    rw [sum_eq_single x0] at this
    · simp [hx0] at this
    · intro x _ hx
      rw [coeff_monomial]
      split_ifs with h1
      · rw [coeff_monomial, if_neg]
        intro h2
        apply hx
        have a := mem x; have b := mem x0
        rw [h1] at h2 a
        exact Subtype.ext (Sigma.ext (by omega) (heq_of_eq h1))
      · simp
    · simp
  · refine natDegree_sum_le_of_forall_le _ _ fun x _ => (natDegree_monomial_le _).trans ?_
    have a := mem x
    rw [Nat.le_div_iff_mul_le hk, mul_comm]; omega
  · intro f hf B hB hP
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ B ?_ ?_
    · intro a ha
      have := congrFun hg ⟨_, hP a ha⟩
      simp only [eval_finset_sum, eval_monomial, eval_mul, eval_pow]
      simpa [v, Finset.sum_apply, mul_assoc] using this
    · have : (eval f (∑ x : idx k t, monomial x.1.2
          (monomial (x.1.1 - k * x.1.2) (g x)))).natDegree ≤ t - 1 := by
        simp only [eval_finset_sum, eval_monomial]
        refine natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans ?_
        have a := mem x
        have b : (monomial (x.1.1 - k * x.1.2) (g x)).natDegree ≤ _ := natDegree_monomial_le _
        have c : (f ^ x.1.2).natDegree ≤ k * x.1.2 :=
          natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hf)
        omega
      omega

/-- The list of words with agreement >= t at distinct points has at most t/k members. -/
theorem list_size (P : Finset (F × F)) (k t : ℕ) (hk : 0 < k) (ht : 2 * k * P.card < t ^ 2) :
    ∃ Lst : Finset F[X], Lst.card ≤ t / k ∧ ∀ f : F[X], f.natDegree ≤ k → ∀ B : Finset F,
      t ≤ B.card → (∀ a ∈ B, (a, f.eval a) ∈ P) → f ∈ Lst := by
  classical
  obtain ⟨Q, h0, hd, h⟩ := sudan P k t hk ht
  refine ⟨Q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' Q).trans hd), ?_⟩
  intro f hf B hB hP
  simpa [h0] using h f hf B hB hP
end SudanListDecoding
#print axioms SudanListDecoding.sudan
#print axioms SudanListDecoding.list_size
