import Model.RO.RGame
namespace E2E.RO
open Classical E2E
variable (U : Setup)

theorem quorum_honest {d : Nat} {L : List (Fin 128)} (q : Quorum U d L) : ∃ i ∈ L, (U.com d).cor i = false := by
  refine Classical.byContradiction fun c => ?_
  have a : L.length ≤ ((U.com d).parties.filter (U.com d).cor).length :=
    List.Nodup.length_le_of_subset q.1 fun x hx => List.mem_filter.2 ⟨q.2.1 hx, by
      cases e : (U.com d).cor x
      · exact absurd ⟨x, hx, e⟩ c
      · rfl⟩
  have b := (U.fit d).2.2.2; have t := (U.fit d).1; have e := q.2.2
  have f : (U.com d).f = ((U.com d).T - 1) / 2 := rfl
  omega
theorem bearers_sub {hd : Head} {i : Id} (h : i ∈ bearers U hd) : i ∈ (U.par hd).hon (U.par hd).places := by
  unfold bearers at h; split at h
  · exact List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_filter.1 h).1, (List.mem_filter.1 h).2⟩
  · exact h
end E2E.RO
