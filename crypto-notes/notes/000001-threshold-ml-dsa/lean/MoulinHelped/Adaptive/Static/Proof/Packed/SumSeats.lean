-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.SumSeats`.
import MoulinHelped.Adaptive.Static.Model.Claims
import MoulinHelped.Adaptive.Static.Proof.AlgSeats
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset
variable {G : Setup} {t : Task G} {j : Party G}

theorem mem_take_sort {α : Type} [LinearOrder α] (s : Finset α) (n : ℕ) (j : α) :
    j ∈ (s.sort (· ≤ ·)).take n ↔ j ∈ s ∧ #{i ∈ s | i < j} < n := by
  have key (hj : j ∈ s) : #{i ∈ s | i < j} = (s.sort (· ≤ ·)).idxOf j := by
    have hm : j ∈ s.sort (· ≤ ·) := (mem_sort _).2 hj
    have lt := List.idxOf_lt_length_of_mem hm
    have srt : (s.sort (· ≤ ·)).Pairwise (· < ·) := (sortedLT_sort s).pairwise
    have e : ({i ∈ s | i < j} : Finset α) = ((s.sort (· ≤ ·)).take ((s.sort (· ≤ ·)).idxOf j)).toFinset := by
      ext i
      rw [mem_filter, List.mem_toFinset, List.mem_take_iff_getElem]
      constructor
      · rintro ⟨hi, hij⟩
        obtain ⟨m, hm', rfl⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).2 hi)
        refine ⟨m, lt_min (not_le.1 fun le => ?_) hm', rfl⟩
        rcases le.eq_or_lt with e | l
        · subst e; rw [List.getElem_idxOf lt] at hij; exact lt_irrefl _ hij
        · have := List.pairwise_iff_getElem.1 srt _ _ lt hm' l
          rw [List.getElem_idxOf lt] at this; exact lt_asymm this hij
      · rintro ⟨m, hm', rfl⟩
        have l := lt_of_lt_of_le hm' (min_le_left _ _)
        have := List.pairwise_iff_getElem.1 srt _ _ (l.trans lt) lt l
        rw [List.getElem_idxOf lt] at this
        exact ⟨(mem_sort (· ≤ ·)).1 (List.getElem_mem _), this⟩
    rw [e, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, min_eq_left lt.le]
  constructor
  · intro h
    have hj := (mem_sort (· ≤ ·)).1 (List.mem_of_mem_take h)
    refine ⟨hj, ?_⟩
    rw [key hj]
    obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 h
    rw [(sort_nodup _ _).idxOf_getElem]
    exact lt_of_lt_of_le hm (min_le_left _ _)
  · rintro ⟨hj, h⟩
    have lt := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj)
    rw [key hj] at h
    exact List.mem_take_iff_getElem.2 ⟨_, lt_min h lt, List.getElem_idxOf lt⟩
theorem mem_firsts : j ∈ t.leastHonest ↔ j ∈ t.holders \ G.corrupt ∧ #{i ∈ t.holders \ G.corrupt | i < j} < t.f + 1 := by
  rw [Task.leastHonest, List.mem_toFinset, mem_take_sort]
theorem firsts_honest : t.leastHonest ⊆ t.parties \ G.corrupt := fun _ h => sdiff_subset_sdiff t.holders_subset subset_rfl (mem_firsts.1 h).1
theorem firsts_card (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : #t.leastHonest = t.f + 1 := by
  have h1 := holders_honest hG ht hn
  rw [Task.leastHonest, List.toFinset_card_of_nodup ((sort_nodup _ _).sublist (List.take_sublist _ _)), List.length_take, length_sort]
  omega
theorem firsts_subset (hG : G.Ok) (ht : t.Ok) : t.leastHonest ⊆ t.rounders \ G.corrupt := fun j hj => by
  obtain ⟨h1, h2⟩ := mem_firsts.1 hj
  refine mem_sdiff.2 ⟨?_, (mem_sdiff.1 h1).2⟩
  rw [Task.rounders, List.mem_toFinset, mem_take_sort]
  refine ⟨(mem_sdiff.1 h1).1, ?_⟩
  have sub : ({i ∈ t.holders | i < j} : Finset (Party G)) ⊆ {i ∈ t.holders \ G.corrupt | i < j} ∪ t.holders ∩ G.corrupt := fun i hi => by
    simp only [mem_filter, mem_union, mem_sdiff, mem_inter] at hi ⊢; tauto
  have := (card_le_card sub).trans (card_union_le ..)
  have := corrupt_holders hG ht
  omega
theorem Task.IsLeader.mem_firsts (h : t.IsLeader j) : j ∈ t.leastHonest := by
  refine MoulinHelped.Adaptive.mem_firsts.2 ⟨Finset.mem_of_min h, ?_⟩
  rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun i hi => not_lt.2 (Finset.min_le_of_eq hi h))]
  omega
theorem rounders_old : t.rounders ⊆ t.parties := fun _ h =>
  t.holders_subset ((mem_sort (· ≤ ·)).1 (List.mem_of_mem_take (List.mem_toFinset.1 h)))
theorem home_eq (ht : t.Ok) (hj : j ∈ t.parties) : G.committee j = t.committee := (mem_filter.1 (ht.1 hj)).2
theorem narrow_home (ht : t.Ok) (hj : j ∈ t.parties) : G.roundingRow (G.committee j) = t.roundingRow := by rw [home_eq ht hj]; rfl
theorem cls_home (hG : G.Ok) (ht : t.Ok) : G.params t.committee = .c32 := by
  obtain ⟨j, hj⟩ := ht.2.1
  exact ((hG.2 t.committee).2.2.resolve_left (Finset.ne_empty_of_mem (ht.1 hj))).2.2
end MoulinHelped.Adaptive
