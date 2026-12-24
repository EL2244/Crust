import Ml87.Pingo.Statement.Base.Family
-- A copy of `Pingo.Rate.Proof.Count`, cut to what is used here.
/-! # Sets that hold a given party, by the size of their meet with an active set -/
namespace Pingo.Rate
open Finset
variable {α : Type} [DecidableEq α]

theorem sum_meet (S A : Finset α) (n : ℕ) (f : ℕ → ℝ) : ∑ G ∈ powersetCard n S, f #(G ∩ A) =
    ∑ a ∈ range (n + 1), (#(S ∩ A)).choose a * (#(S \ A)).choose (n - a) * f a := by
  rw [← sum_fiberwise_of_maps_to (g := fun G => #(G ∩ A)) (t := range (n + 1)) fun G hG =>
    mem_range_succ_iff.2 ((card_le_card inter_subset_left).trans (mem_powersetCard.1 hG).2.le)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_congr rfl fun G hG => by rw [(mem_filter.1 hG).2], sum_const, nsmul_eq_mul, ← Nat.cast_mul, ← card_powersetCard,
    ← card_powersetCard, ← card_product]
  have ha := mem_range_succ_iff.1 ha
  congr 2
  refine card_nbij' (fun G => (G ∩ A, G \ A)) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_
  · intro G hG
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq] at hG
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_inter_right hG.1.1, hG.2⟩, sdiff_subset_sdiff hG.1.1 Subset.rfl, by
      have := card_inter_add_card_sdiff G A; omega⟩
  · rintro ⟨X, Y⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have d : Disjoint Y A := disjoint_of_subset_left h3 sdiff_disjoint
    have x : X ⊆ A := h1.trans inter_subset_right
    simp only [coe_filter, mem_powersetCard, Set.mem_setOf_eq]
    refine ⟨⟨union_subset (h1.trans inter_subset_left) (h3.trans sdiff_subset), ?_⟩, ?_⟩
    · rw [card_union_of_disjoint (disjoint_of_subset_left x d.symm)]; omega
    · rw [union_inter_distrib_right, inter_eq_left.2 x, disjoint_iff_inter_eq_empty.1 d, union_empty, h2]
  · intro G _; ext; simp; tauto
  · rintro ⟨X, Y⟩ h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard] at h
    have d : Disjoint Y A := disjoint_of_subset_left h.2.1 sdiff_disjoint
    have x : X ⊆ A := h.1.1.trans inter_subset_right
    simp only [union_inter_distrib_right, inter_eq_left.2 x, disjoint_iff_inter_eq_empty.1 d, union_empty, union_sdiff_distrib,
      sdiff_eq_empty_iff_subset.2 x, empty_union, sdiff_eq_self_of_disjoint d]

theorem sum_holding [Fintype α] {W A : Finset α} {i : α} (hW : i ∈ W) (hA : i ∈ A) {s : ℕ} (hs : 0 < s) (f : ℕ → ℝ) :
    ∑ G : {G : Finset α // #G = s} with i ∈ G.1 ∧ G.1 ⊆ W, f (#(G.1 ∩ A) - 1) =
      ∑ a ∈ range s, (#(W ∩ A) - 1).choose a * (#(W \ A)).choose (s - 1 - a) * f a := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  have e1 : #(W.erase i ∩ A) = #(W ∩ A) - 1 := by rw [erase_inter, card_erase_of_mem (mem_inter.2 ⟨hW, hA⟩)]
  have e2 : W.erase i \ A = W \ A := by ext x; simp; intro h _ e; exact h (e ▸ hA)
  rw [Nat.add_sub_cancel, ← e1, ← e2, ← sum_meet]
  refine sum_bij' (fun G _ => G.1.erase i) (fun G hG => ⟨insert i G, ?_⟩) ?_ ?_ ?_ ?_ ?_
  · have := mem_powersetCard.1 hG
    rw [card_insert_of_notMem fun h => by simpa using this.1 h, this.2]
  · intro G hG
    have := (mem_filter.1 hG).2
    exact mem_powersetCard.2 ⟨erase_subset_erase _ this.2, by rw [card_erase_of_mem this.1, G.2]; rfl⟩
  · intro G hG
    exact mem_filter.2 ⟨mem_univ _, mem_insert_self _ _, insert_subset hW ((mem_powersetCard.1 hG).1.trans (erase_subset _ _))⟩
  · intro G hG; exact Subtype.ext (insert_erase (mem_filter.1 hG).2.1)
  · intro G hG; exact erase_insert fun h => by simpa using (mem_powersetCard.1 hG).1 h
  · intro G hG
    rw [erase_inter, card_erase_of_mem (mem_inter.2 ⟨(mem_filter.1 hG).2.1, hA⟩)]
end Pingo.Rate
