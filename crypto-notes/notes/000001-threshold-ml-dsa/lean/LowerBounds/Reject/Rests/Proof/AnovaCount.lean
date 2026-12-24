import LowerBounds.Reject.Rests.Statement
/-! # The weights 1/k over sets of k rows -/
noncomputable section
namespace LowerBounds.Reject.Rests.Anova
open Finset

theorem sum_choose {r : ℕ} (hr : 0 < r) (T : ℕ) : ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * k.choose r = T.choose r / r := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hr.ne'
  induction T with
  | zero => simp
  | succ T ih =>
    have h : ((T + 1 : ℕ) : ℝ) * T.choose r = (T + 1).choose (r + 1) * (r + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq T r
    have h' : (((T + 1).choose (r + 1) : ℕ) : ℝ) = T.choose r + T.choose (r + 1) := by exact_mod_cast Nat.choose_succ_succ T r
    rw [sum_Icc_succ_top (Nat.le_add_left 1 T), ih, h']
    rw [h'] at h
    field_simp
    linear_combination -h

variable {T : ℕ}

/-- A set of `r` rows has the weight `1 / r`. -/
theorem weight {B : Finset (Fin T)} (hB : B.Nonempty) :
    ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * (#{A ∈ powersetCard k (univ : Finset (Fin T)) | B ⊆ A} / T.choose k) = 1 / #B := by
  have hT : #B ≤ T := by simpa using card_le_univ B
  have h0 : (0 : ℝ) < T.choose #B := by exact_mod_cast Nat.choose_pos hT
  have e : ∀ k ∈ Icc 1 T, 1 / (k : ℝ) * (#{A ∈ powersetCard k (univ : Finset (Fin T)) | B ⊆ A} / T.choose k) =
      1 / (k : ℝ) * k.choose #B / T.choose #B := fun k hk => by
    have hk0 : (0 : ℝ) < T.choose k := by exact_mod_cast Nat.choose_pos (mem_Icc.1 hk).2
    rw [mul_div_assoc]
    congr 1
    rcases le_or_gt #B k with h | h
    · rw [card_filter_powersetCard_subset B univ k (subset_univ _) h, card_univ, Fintype.card_fin, div_eq_div_iff hk0.ne' h0.ne',
        mul_comm, mul_comm (k.choose #B : ℝ)]
      exact_mod_cast (Nat.choose_mul h).symm
    · rw [Nat.choose_eq_zero_of_lt h, filter_false_of_mem fun A hA hs =>
        (card_le_card hs).not_gt ((mem_powersetCard.1 hA).2 ▸ h)]
      simp
  rw [sum_congr rfl e, ← sum_div, sum_choose hB.card_pos]
  field_simp

theorem drop (x : Finset (Fin T) → ℝ) (A : Finset (Fin T)) :
    ∑ B ∈ A.powerset, x B - ∑ B ∈ (∅ : Finset (Fin T)).powerset, x B = ∑ B with B.Nonempty, if B ⊆ A then x B else 0 := by
  rw [powerset_empty, sum_singleton, ← sum_erase_eq_sub (empty_mem_powerset A), ← sum_filter]
  congr 1; ext B
  simp [nonempty_iff_ne_empty]

/-- The bound on a covariance, from its orthogonal parts. -/
theorem parts {x y z : Finset (Fin T) → ℝ} {t : ℝ} (h : ∀ B, B.Nonempty → 2 * t * y B ≤ t ^ 2 * (x B / #B) + #B * z B) :
    2 * t * (∑ B ∈ univ.powerset, y B - ∑ B ∈ (∅ : Finset (Fin T)).powerset, y B) ≤
      t ^ 2 * ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * ((∑ A ∈ powersetCard k univ,
        (∑ B ∈ A.powerset, x B - ∑ B ∈ (∅ : Finset (Fin T)).powerset, x B)) / T.choose k) +
      ∑ h, (∑ B ∈ univ.powerset, z B - ∑ B ∈ ({h}ᶜ : Finset (Fin T)).powerset, z B) := by
  have e1 : ∑ k ∈ Icc 1 T, 1 / (k : ℝ) * ((∑ A ∈ powersetCard k univ,
      (∑ B ∈ A.powerset, x B - ∑ B ∈ (∅ : Finset (Fin T)).powerset, x B)) / T.choose k) = ∑ B with B.Nonempty, x B / #B := by
    simp only [drop]
    simp_rw [sum_comm (s := powersetCard _ univ), sum_div, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun B hB => ?_
    rw [div_eq_mul_one_div (x B), ← weight (mem_filter.1 hB).2, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, ← sum_div, ← sum_filter, sum_const, nsmul_eq_mul]; ring
  have e2 : ∑ h, (∑ B ∈ univ.powerset, z B - ∑ B ∈ ({h}ᶜ : Finset (Fin T)).powerset, z B) = ∑ B with B.Nonempty, #B * z B := by
    have : ∀ h : Fin T, ∑ B ∈ univ.powerset, z B - ∑ B ∈ ({h}ᶜ : Finset (Fin T)).powerset, z B =
        ∑ B, if h ∈ B then z B else 0 := fun h => by
      rw [← sum_sdiff_eq_sub (powerset_mono.2 (subset_univ _)), ← sum_filter]
      congr 1; ext B
      simp [subset_compl_singleton]
    simp only [this]
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun B _ => ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    split_ifs with hB
    · rfl
    · simp [not_nonempty_iff_eq_empty.1 hB]
  rw [e1, e2, drop, mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun B hB => by rw [if_pos (subset_univ _)]; exact h B (mem_filter.1 hB).2

end LowerBounds.Reject.Rests.Anova
