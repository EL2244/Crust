import Gyre.Reshare.Proof.Pick
/-! # The newcomer's decoder needs no search -/
namespace Gyre.Reshare
open Common Classical Finset
open Gyre.Engine (Setup Party Poly)
variable {p : Setup}

/-- `pick` gives the values at 0 of the one family of polynomials on which enough givers lie, and twice the number of givers left out is under the distance
`#J - f` of the Reed–Solomon code on `J`. So unique decoding, entry by entry, and a count of the givers that fit compute it. -/
theorem pick_decodes {c : Committee p} (ok : c.Ok) {J : Finset (Party p)} (hJ : J ⊆ c.members) (v x) :
    (pick c J v = some x ↔ ∃ P, max (2 * c.f + 1) (#J - c.f) ≤ #{i ∈ J | c.Through v {i} P} ∧ x = fun k => P k 0) ∧
      (2 * c.f + 1 ≤ #J → 2 * (#J - max (2 * c.f + 1) (#J - c.f)) < #J - c.f) := by
  refine ⟨⟨fun h => ?_, fun ⟨P, n, e⟩ => ?_⟩, by omega⟩
  · obtain ⟨G, a, b, d, ⟨P, t⟩, -⟩ := pick_some h
    refine ⟨P, le_trans (by omega) (card_le_card fun i hi => mem_filter.2 ⟨a hi, t.mono (singleton_subset_iff.2 hi)⟩), ?_⟩
    exact Option.some.inj (h.symm.trans (pick_unique ok hJ a b d t))
  · obtain ⟨j, hj⟩ := card_pos.1 (lt_of_lt_of_le (by omega) n)
    exact e ▸ pick_unique ok hJ (filter_subset (c.Through v {·} P) J) (by omega) (by omega) fun k =>
      ⟨((mem_filter.1 hj).2 k).1, fun i hi => ((mem_filter.1 hi).2 k).2 i (mem_singleton_self i)⟩
end Gyre.Reshare
