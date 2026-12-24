import MoulinMajority.Proof.Selection.SkewPlan
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem marked_count_le {L K : Finset (Party G)} {p : Selector G} (hLK : L ⊆ K) (hI : p.Inv ρ L) (hmK : p.marked ⊆ K) :
    #p.marked + (apart (among p.disputes p.marked)).length ≤ #K := by
  have hA := pairs_le (M := L \ p.marked) (apart (among p.disputes p.marked)) (apart_pairwise _) fun e he => by
    obtain ⟨he, hd⟩ := mem_among.1 ((apart_sublist _).subset he)
    obtain ⟨i, hie, hiL⟩ := not_disjoint_iff.1 (hI.pairs e he).2.2
    exact not_disjoint_iff.2 ⟨i, hie, mem_sdiff.2 ⟨hiL, disjoint_left.1 hd hie⟩⟩
  have h1 := card_sdiff_add_card L p.marked
  have h2 := card_le_card (union_subset hLK hmK)
  omega

theorem ledger_init {L K : Finset (Party G)} {p : Selector G} (hLK : L ⊆ K) (hI : p.Inv ρ L) (hmK : p.marked ⊆ K)
    (hKe : #K ≤ #(G.members ρ) - G.threshold ρ) (hreach : #(G.members ρ) - G.threshold ρ - #K ≤ (apart (among p.disputes p.marked)).length) :
    Ledger ρ K p ((apart (among p.disputes p.marked)).take (#(G.members ρ) - G.threshold ρ - #K))
      ((p.marked.sort (· ≤ ·)).map fun x => ({x} : Finset (Party G))) := by
  have hc := marked_count_le hLK hI hmK
  set xs := p.marked.sort (· ≤ ·) with hxs
  have hnd : xs.Nodup := Finset.sort_nodup _ _
  have hlen : xs.length = #p.marked := Finset.length_sort _
  refine ⟨rfl, by rw [List.length_take]; omega, fun A hA => ?_, fun i hi => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
    have hxm : x ∈ p.marked := (Finset.mem_sort _).1 hx
    refine ⟨?_, Or.inl ⟨x, hxm, rfl⟩⟩
    rw [disjoint_singleton_left]; intro hxe
    obtain ⟨e, he, hxe⟩ := mem_ends.1 hxe
    exact disjoint_left.1 (mem_among.1 ((apart_sublist _).subset ((List.take_sublist _ _).subset he))).2 hxe hxm
  · rw [List.length_map] at hi
    refine ⟨(xs.take i).toFinset, ?_, ?_, fun h hh => ?_⟩
    · have := List.toFinset_card_le (xs.take i)
      rw [List.length_take] at this; omega
    · simp only [List.getElem_map, disjoint_singleton_left, List.mem_toFinset]
      intro hin
      obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 hin
      rw [List.getElem_take] at hke
      have := (List.Nodup.getElem_inj_iff hnd).1 hke
      rw [List.length_take] at hk; omega
    · simp only [List.getElem_map, disjoint_singleton_left, List.mem_toFinset, not_not]
      exact List.mem_iff_getElem.2 ⟨h, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
end MoulinMajority.Bound
