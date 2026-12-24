import LowerBounds.Reject.Masked.Counts.Proof.Defs
/-! # Means over all placements, and counts of pairs of subsets -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts.Place
open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Pairs of sets with equal sizes and equal intersection sizes differ by a permutation. -/
theorem exists_perm {B B' C C' : Finset α} (h1 : #B = #C) (h2 : #B' = #C') (h3 : #(B ∩ B') = #(C ∩ C')) :
    ∃ τ : Equiv.Perm α, B.map τ.toEmbedding = C ∧ B'.map τ.toEmbedding = C' := by
  have key : ∀ (B B' : Finset α) (c : Bool × Bool), Fintype.card {x // (decide (x ∈ B), decide (x ∈ B')) = c} =
      if c.1 then (if c.2 then #(B ∩ B') else #B - #(B ∩ B')) else
        if c.2 then #B' - #(B ∩ B') else Fintype.card α - (#B + #B' - #(B ∩ B')) := by
    rintro B B' ⟨b, b'⟩
    rw [Fintype.card_subtype]
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_true, if_false]
    · rw [← card_union_add_card_inter, Nat.add_sub_cancel, ← card_compl]; congr 1; ext x; simp
    · rw [inter_comm, ← card_sdiff_add_card_inter B' B, Nat.add_sub_cancel]; congr 1; ext x; simp [and_comm]
    · rw [← card_sdiff_add_card_inter B B', Nat.add_sub_cancel]; congr 1; ext x; simp
    · congr 1; ext x; simp
  let e := fun c : Bool × Bool => Fintype.equivOfCardEq (α := {x // (decide (x ∈ B), decide (x ∈ B')) = c})
    (β := {x // (decide (x ∈ C), decide (x ∈ C')) = c}) (by rw [key, key, h1, h2, h3])
  have h := fun x => Equiv.ofFiberEquiv_map e x
  simp only [Prod.mk.injEq, decide_eq_decide] at h
  refine ⟨Equiv.ofFiberEquiv e, ?_, ?_⟩ <;> ext y <;> obtain ⟨x, rfl⟩ := (Equiv.ofFiberEquiv e).surjective y
  · rw [(h x).1]; exact mem_map' (Equiv.toEmbedding _)
  · rw [(h x).2]; exact mem_map' (Equiv.toEmbedding _)

/-- For a kernel bounded by 1 and weights on pairs of sets of one size, some placement gives a weighted sum under the sum
of the absolute weights of the intersection sizes. -/
theorem exists_placement {ι : Type} [Fintype ι] (G : Finset α → Finset α → ℝ) (hG : ∀ B B', |G B B'| ≤ 1) {k : ℕ}
    (s : ι → Finset α) (hs : ∀ p, #(s p) = k) (Y : ι → ι → ℝ) (n : ℕ) (y : ℕ → ℝ)
    (hy : ∀ φ : ℕ → ℝ, ∑ p, ∑ p', Y p p' * φ #(s p ∩ s p') = ∑ c ∈ range n, y c * φ c) :
    ∃ σ : Equiv.Perm α, ∑ p, ∑ p', Y p p' * G ((s p).map σ.toEmbedding) ((s p').map σ.toEmbedding) ≤ ∑ c ∈ range n, |y c| := by
  classical
  let g := fun B B' : Finset α => ∑ σ : Equiv.Perm α, G (B.map σ.toEmbedding) (B'.map σ.toEmbedding)
  have hg : ∀ B B', |g B B'| ≤ ∑ _σ : Equiv.Perm α, 1 := fun B B' =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => hG _ _)
  have move : ∀ (τ : Equiv.Perm α) B B', g (B.map τ.toEmbedding) (B'.map τ.toEmbedding) = g B B' := fun τ B B' => by
    simp only [g, map_map]
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl
  let φ := fun c : ℕ => if h : ∃ q : ι × ι, #(s q.1 ∩ s q.2) = c then g (s h.choose.1) (s h.choose.2) else 0
  have hφ : ∀ p p', g (s p) (s p') = φ #(s p ∩ s p') := fun p p' => by
    have h : ∃ q : ι × ι, #(s q.1 ∩ s q.2) = #(s p ∩ s p') := ⟨(p, p'), rfl⟩
    obtain ⟨τ, e1, e2⟩ := exists_perm ((hs _).trans (hs p).symm) ((hs _).trans (hs p').symm) h.choose_spec
    simp only [φ, dif_pos h]
    rw [← move τ (s h.choose.1), e1, e2]
  have hφ' : ∀ c, |φ c| ≤ ∑ _σ : Equiv.Perm α, 1 := fun c => by
    simp only [φ]; split_ifs
    · exact hg _ _
    · rw [abs_zero]; positivity
  refine (exists_le_of_sum_le univ_nonempty ?_).imp fun σ h => h.2
  calc ∑ σ : Equiv.Perm α, ∑ p, ∑ p', Y p p' * G ((s p).map σ.toEmbedding) ((s p').map σ.toEmbedding)
      = ∑ p, ∑ p', Y p p' * g (s p) (s p') := by
        rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun p' _ => (mul_sum _ _ _).symm
    _ = ∑ c ∈ range n, y c * φ c := by simp_rw [hφ]; exact hy φ
    _ ≤ ∑ c ∈ range n, |y c| * ∑ _σ : Equiv.Perm α, 1 := sum_le_sum fun c _ =>
        (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hφ' c) (abs_nonneg _)))
    _ = _ := by rw [← sum_mul, mul_sum]; simp

omit [Fintype α] in
/-- Subsets of size `a'` of `s` that meet `A ⊆ s` in `c` elements. -/
theorem card_meet {s A : Finset α} (hA : A ⊆ s) (a' c : ℕ) : #{A' ∈ powersetCard a' s | #(A ∩ A') = c} =
    if c ≤ a' then (#A).choose c * (#s - #A).choose (a' - c) else 0 := by
  split_ifs with hc
  · rw [← card_powersetCard, ← card_sdiff_of_subset hA, ← card_powersetCard, ← card_product]
    refine card_nbij' (fun A' => (A ∩ A', A' \ A)) (fun q => q.1 ∪ q.2) (fun A' h => ?_) (fun q h => ?_) (fun A' h => ?_)
      fun q h => ?_
    · simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at h
      simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
      refine ⟨⟨inter_subset_left, h.2⟩, sdiff_subset_sdiff h.1.1 le_rfl, ?_⟩
      have := card_sdiff_add_card_inter A' A
      rw [inter_comm] at this; omega
    · simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      have d : Disjoint A q.2 := disjoint_sdiff.mono_right h3
      simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq]
      refine ⟨⟨union_subset (h1.trans hA) (h3.trans sdiff_subset), ?_⟩, ?_⟩
      · rw [card_union_of_disjoint (d.mono_left h1)]; omega
      · rw [inter_union_distrib_left, inter_eq_right.2 h1, disjoint_iff_inter_eq_empty.1 d, union_empty, h2]
    · ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
      obtain ⟨⟨h1, -⟩, h3, -⟩ := h
      refine Prod.ext ?_ ?_ <;> ext x <;> have := @h1 x <;> have := @h3 x <;>
        simp only [mem_union, mem_inter, mem_sdiff] at * <;> tauto
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro A' h e
    have := card_le_card (inter_subset_right (s₁ := A) (s₂ := A'))
    rw [(mem_powersetCard.1 h).2] at this; omega

omit [Fintype α] in
/-- A sum over pairs of subsets of given sizes that reads only the size of their intersection. -/
theorem sum_pairs (s : Finset α) (a a' n : ℕ) (hn : a' < n) (f : ℕ → ℝ) :
    ∑ A ∈ powersetCard a s, ∑ A' ∈ powersetCard a' s, f #(A ∩ A') =
      ∑ c ∈ range n, ((if c ≤ a' then (#s).choose a * (a.choose c * (#s - a).choose (a' - c)) else 0 : ℕ) : ℝ) * f c := by
  have one : ∀ A ∈ powersetCard a s, ∑ A' ∈ powersetCard a' s, f #(A ∩ A') =
      ∑ c ∈ range n, ((if c ≤ a' then a.choose c * (#s - a).choose (a' - c) else 0 : ℕ) : ℝ) * f c := fun A hA => by
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hA
    rw [← sum_fiberwise_of_maps_to (t := range n) (g := fun A' => #(A ∩ A')) fun A' h => mem_range.2
      (((card_le_card inter_subset_right).trans_eq (mem_powersetCard.1 h).2).trans_lt hn)]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_congr rfl (g := fun _ => f c) fun A' h => by rw [(mem_filter.1 h).2], sum_const, card_meet h1, h2, nsmul_eq_mul]
  rw [sum_congr rfl one, sum_const, card_powersetCard, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> push_cast <;> ring

end LowerBounds.Reject.Masked.Counts.Place
