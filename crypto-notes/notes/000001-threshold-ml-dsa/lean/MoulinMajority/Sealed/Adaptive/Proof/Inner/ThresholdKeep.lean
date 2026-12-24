import MoulinMajority.Sealed.Adaptive.Proof.Inner.ThresholdLineageCore
/-! # Each task has a party that stands -/
namespace MoulinMajority.Adaptive.Threshold
open Finset
variable {G : Setup} [Bad]
theorem exists_honest (hG : G.Ok) {t : Task G} (ok : t.Ok) : ∃ j ∈ t.parties, j ∉ G.corrupt := by
  by_contra h
  push Not at h
  obtain ⟨j, m⟩ := ok.2.1
  have a := (hG.2 t.committee).2.1
  have b := ((hG.2 t.committee).2.2.resolve_left (ne_empty_of_mem (ok.1 m))).1
  have c := card_le_card (show t.parties ⊆ G.members t.committee ∩ G.corrupt from fun x v => mem_inter.2 ⟨ok.1 v, h x v⟩)
  have d := ok.2.2.1
  unfold Setup.f at a; omega
end MoulinMajority.Adaptive.Threshold
