import Mathlib
/-! # Least vertex covers and disjoint edges

The coordinator's selection rule reads a graph of disputes. Two facts on finite graphs bound the number of failed
sets. The ends of some disjoint edges hold all of any least vertex cover. If each edge meets a set L, then a least
cover has at most #L vertices, and at most #L edges are pairwise disjoint. -/

namespace MoulinMajority

open Finset

variable {α : Type*} [DecidableEq α]

/-- Each edge has an end in U. -/
def IsCover (E : Finset (Finset α)) (U : Finset α) : Prop := ∀ e ∈ E, (e ∩ U).Nonempty

/-- U is a cover, and no cover has fewer vertices. -/
def IsLeastCover (E : Finset (Finset α)) (U : Finset α) : Prop :=
  IsCover E U ∧ ∀ W, IsCover E W → #U ≤ #W

theorem cover_matching_of_no_inner_edge (E : Finset (Finset α)) (hE : ∀ e ∈ E, #e = 2)
    (U : Finset α) (hU : IsLeastCover E U) (hind : ∀ e ∈ E, ¬e ⊆ U) :
    ∃ M ⊆ E, (M : Set (Finset α)).PairwiseDisjoint id ∧ U ⊆ M.biUnion id := by
  let t : U → Finset α := fun u => (E.filter (fun e => u.1 ∈ e)).biUnion (fun e => e \ U)
  have hout : ∀ e ∈ E, ∃ v ∈ e, v ∉ U := by
    intro e he
    by_contra h
    push Not at h
    exact hind e he h
  have hall : ∀ S : Finset U, #S ≤ #(S.biUnion t) := by
    intro S
    by_contra hlt
    push Not at hlt
    let S' : Finset α := S.map (Function.Embedding.subtype _)
    have hS'U : S' ⊆ U := by
      intro x hx
      obtain ⟨u, -, rfl⟩ := mem_map.mp hx
      exact u.2
    have hcov : IsCover E ((U \ S') ∪ S.biUnion t) := by
      intro e he
      obtain ⟨w, hw⟩ := hU.1 e he
      rw [mem_inter] at hw
      by_cases hwS : w ∈ S'
      · obtain ⟨v, hve, hvU⟩ := hout e he
        refine ⟨v, mem_inter.mpr ⟨hve, mem_union_right _ ?_⟩⟩
        obtain ⟨u, huS, rfl⟩ := mem_map.mp hwS
        exact mem_biUnion.mpr ⟨u, huS,
          mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hw.1⟩, mem_sdiff.mpr ⟨hve, hvU⟩⟩⟩
      · exact ⟨w, mem_inter.mpr ⟨hw.1, mem_union_left _ (mem_sdiff.mpr ⟨hw.2, hwS⟩)⟩⟩
    have h1 := hU.2 _ hcov
    have h2 := card_union_le (U \ S') (S.biUnion t)
    have h3 : #(U \ S') = #U - #S' := card_sdiff_of_subset hS'U
    have h4 : #S' = #S := card_map _
    have h5 : #S' ≤ #U := card_le_card hS'U
    omega
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hedge : ∀ u : U, ∃ e ∈ E, u.1 ∈ e ∧ f u ∈ e ∧ f u ∉ U := by
    intro u
    obtain ⟨e, he, hfe⟩ := mem_biUnion.mp (hft u)
    obtain ⟨he, hue⟩ := mem_filter.mp he
    obtain ⟨hfe, hfU⟩ := mem_sdiff.mp hfe
    exact ⟨e, he, hue, hfe, hfU⟩
  choose g hgE hug hfg hfU using hedge
  have hgeq : ∀ u : U, g u = {u.1, f u} := by
    intro u
    symm
    apply eq_of_subset_of_card_le
    · intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hug u
      · exact hfg u
    · rw [hE _ (hgE u), card_pair (fun h => hfU u (by rw [← h]; exact u.2))]
  refine ⟨univ.image g, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨u, -, rfl⟩ := mem_image.mp he
    exact hgE u
  · intro e he e' he' hne
    obtain ⟨u, -, rfl⟩ := mem_image.mp (mem_coe.mp he)
    obtain ⟨u', -, rfl⟩ := mem_image.mp (mem_coe.mp he')
    have huu : u ≠ u' := fun h => hne (by rw [h])
    show Disjoint (g u) (g u')
    rw [hgeq, hgeq, disjoint_left]
    intro x hx hx'
    rw [mem_insert, mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact huu (Subtype.ext h)
    · exact hfU u' (by rw [← h]; exact u.2)
    · exact hfU u (by rw [h]; exact u'.2)
    · exact huu (hfinj h)
  · intro u hu
    exact mem_biUnion.mpr ⟨g ⟨u, hu⟩, mem_image_of_mem _ (mem_univ _), hug ⟨u, hu⟩⟩

theorem cover_matching (E : Finset (Finset α)) (hE : ∀ e ∈ E, #e = 2) (U : Finset α)
    (hU : IsLeastCover E U) :
    ∃ M ⊆ E, (M : Set (Finset α)).PairwiseDisjoint id ∧ U ⊆ M.biUnion id := by
  suffices h : ∀ m, ∀ (E : Finset (Finset α)) (U : Finset α), #U = m → (∀ e ∈ E, #e = 2) →
      IsLeastCover E U → ∃ M ⊆ E, (M : Set (Finset α)).PairwiseDisjoint id ∧ U ⊆ M.biUnion id
    from h _ E U rfl hE hU
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro E U hn hE hU
    by_cases hin : ∃ e ∈ E, e ⊆ U
    ·
      obtain ⟨e0, he0, he0U⟩ := hin
      have h2 : #e0 = 2 := hE e0 he0
      have h3 : #(U \ e0) = #U - #e0 := card_sdiff_of_subset he0U
      have h4 : #e0 ≤ #U := card_le_card he0U
      have hU' : IsLeastCover (E.filter (fun e => Disjoint e e0)) (U \ e0) := by
        refine ⟨fun e he => ?_, fun W hW => ?_⟩
        · rw [mem_filter] at he
          obtain ⟨w, hw⟩ := hU.1 e he.1
          rw [mem_inter] at hw
          exact ⟨w, mem_inter.mpr ⟨hw.1, mem_sdiff.mpr ⟨hw.2, disjoint_left.mp he.2 hw.1⟩⟩⟩
        · have hcov : IsCover E (W ∪ e0) := by
            intro e he
            by_cases hd : Disjoint e e0
            · obtain ⟨w, hw⟩ := hW e (mem_filter.mpr ⟨he, hd⟩)
              rw [mem_inter] at hw
              exact ⟨w, mem_inter.mpr ⟨hw.1, mem_union_left _ hw.2⟩⟩
            · obtain ⟨w, hwe, hw0⟩ := not_disjoint_iff.mp hd
              exact ⟨w, mem_inter.mpr ⟨hwe, mem_union_right _ hw0⟩⟩
          have h1 := hU.2 _ hcov
          have h5 := card_union_le W e0
          omega
      obtain ⟨M', hM'E, hM'd, hUM'⟩ := ih _ (by omega) _ (U \ e0) rfl
        (fun e he => hE e (mem_filter.mp he).1) hU'
      refine ⟨insert e0 M', insert_subset he0 (hM'E.trans (filter_subset _ _)), ?_, ?_⟩
      · rw [coe_insert]
        exact hM'd.insert fun e he _ => (mem_filter.mp (hM'E he)).2.symm
      · intro u hu
        by_cases hu0 : u ∈ e0
        · exact mem_biUnion.mpr ⟨e0, mem_insert_self _ _, hu0⟩
        · obtain ⟨e, he, hue⟩ := mem_biUnion.mp (hUM' (mem_sdiff.mpr ⟨hu, hu0⟩))
          exact mem_biUnion.mpr ⟨e, mem_insert_of_mem he, hue⟩
    · push Not at hin
      exact cover_matching_of_no_inner_edge E hE U hU hin

theorem exists_leastCover_le (E : Finset (Finset α)) (L : Finset α) (hL : IsCover E L) :
    ∃ U, IsLeastCover E U ∧ #U ≤ #L := by
  classical
  have hex : ∃ m, ∃ U, IsCover E U ∧ #U = m := ⟨#L, L, hL, rfl⟩
  obtain ⟨U, hU, hUm⟩ := Nat.find_spec hex
  refine ⟨U, ⟨hU, fun W hW => ?_⟩, ?_⟩
  · rw [hUm]
    exact Nat.find_min' hex ⟨W, hW, rfl⟩
  · rw [hUm]
    exact Nat.find_min' hex ⟨L, hL, rfl⟩

end MoulinMajority
