import LowerBounds.Signer.Statement.Helpers
/-! # Proof that helpers cannot agree on a lost point -/
namespace LowerBounds.Signer.Helpers.Proof
open Finset Polynomial

theorem tie : Tie := by
  intro F P _ _ _ f x t K H H' u d hK hH hH' hU ht hu u' a
  refine ⟨?_, ⟨hK.le, hu, fun i hi => if_neg hi⟩, hH'.le, ?_, fun i hi => ?_⟩
  · have : ∏ i ∈ H, (t - x i) ≠ 0 := prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 (ht i hi).symm
    simp only [u', shifted, eval_add, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [div_mul_cancel₀ _ this]
  · refine (natDegree_add_le _ _).trans (max_le hu ((natDegree_C_mul_le _ _).trans ?_))
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [hH]
  · by_cases hk : i ∈ K
    · exact if_pos hk
    · have : i ∈ H := by
        have := hU ▸ mem_univ i
        simp only [mem_union] at this
        tauto
      simp only [a, answers, hk, if_false, u', shifted, eval_add, eval_mul, eval_prod, eval_sub, eval_X, eval_C]
      rw [prod_eq_zero (f := fun k => x i - x k) this (sub_self _), mul_zero, add_zero]

/-- A distribution gives one of two values a chance of at most 1/2. -/
theorem half {F : Type} (μ : PMF F) {a b : F} (h : a ≠ b) : μ a ≤ 1 / 2 ∨ μ b ≤ 1 / 2 := by
  classical
  by_contra hn
  push Not at hn
  have h1 : μ a + μ b ≤ 1 := by
    rw [← sum_pair h, ← μ.tsum_coe]
    exact ENNReal.sum_le_tsum _
  have h2 := ENNReal.add_lt_add hn.1 hn.2
  rw [ENNReal.add_halves] at h2
  exact absurd h1 (not_le.2 h2)

theorem noRule : NoRule := by
  intro F P _ _ f x t s s' hs hN ht h0
  classical
  obtain ⟨K, -, hK⟩ := exists_subset_card_eq (s := (univ : Finset P)) (n := f) (by rw [card_univ]; omega)
  obtain ⟨H, hH, cH⟩ := exists_subset_card_eq (s := Kᶜ) (n := f) (by rw [card_compl]; omega)
  have hd : Disjoint K H := disjoint_right.2 fun i hi => mem_compl.1 (hH hi)
  obtain ⟨h1, h2, h3⟩ := tie F P f x 0 K H (K ∪ H)ᶜ (C s) (s' - s) hK cH
    (by rw [card_compl, card_union_of_disjoint hd]; omega) (union_compl _) (fun i _ => h0 i) (by simp)
  have ne : (C s).eval t ≠ (shifted x H 0 (C s) (s' - s)).eval t := by
    have a : ∏ i ∈ H, ((0 : F) - x i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (h0 i).symm
    have b : ∏ i ∈ H, (t - x i) ≠ 0 := prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (ht i).symm
    simp only [shifted, eval_add, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    intro h
    have := left_eq_add.1 h
    rcases mul_eq_zero.1 this with h | h
    · exact hs (sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right a)).symm
    · exact b h
  exact ⟨_, _, _, _, _, h2, h3, by simp, by rw [h1]; simp, ne, fun rule => half _ ne⟩

end LowerBounds.Signer.Helpers.Proof
