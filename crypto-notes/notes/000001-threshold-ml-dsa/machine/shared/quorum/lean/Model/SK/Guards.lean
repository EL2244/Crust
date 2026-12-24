import Model.RO.RGame
namespace E2E.RO
open Classical E2E
variable (U : Setup)

theorem some_honest {d : Nat} {L : List (Fin 128)} (nd : L.Nodup) (m : L ⊆ (U.com d).parties) (e : (U.com d).b ≤ L.length) :
    ∃ i ∈ L, (U.com d).cor i = false := by
  refine Classical.byContradiction fun c => ?_
  have a : L.length ≤ ((U.com d).parties.filter (U.com d).cor).length :=
    List.Nodup.length_le_of_subset nd fun x hx => List.mem_filter.2 ⟨m hx, by
      cases e : (U.com d).cor x
      · exact absurd ⟨x, hx, e⟩ c
      · rfl⟩
  have b := (U.fit d).2.2.2; have t := (U.fit2 d).2.2.1
  omega
end E2E.RO
