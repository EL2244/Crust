import MoulinMajority.Adaptive.Proof.SplitDefs
/-! # A list of sets that meets each committee in each set that it bears -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
variable {G : Setup}

/-- The sets of at most f members of committee ρ. -/
def small (G : Setup) (ρ : ℕ) : Finset (Finset (Party G)) := {s ∈ (G.members ρ).powerset | #s ≤ G.f ρ}
theorem card_small {ρ : ℕ} (h : (G.members ρ).Nonempty) : #(small G ρ) ≤ G.sets := by
  obtain ⟨j, hj⟩ := h
  obtain rfl : G.committee j = ρ := (mem_filter.1 hj).2
  refine le_trans ?_ (le_sup (f := fun j : Party G => ∑ i ∈ range (G.f (G.committee j) + 1), (#(G.members (G.committee j))).choose i) (mem_univ j))
  refine le_trans (card_le_card (t := (range (G.f (G.committee j) + 1)).biUnion fun i => powersetCard i (G.members (G.committee j))) fun s hs => ?_)
    (card_biUnion_le.trans_eq (sum_congr rfl fun i _ => card_powersetCard ..))
  obtain ⟨h1, h2⟩ := mem_filter.1 hs
  exact mem_biUnion.2 ⟨#s, mem_range.2 (Nat.lt_succ_of_le h2), mem_powersetCard.2 ⟨mem_powerset.1 h1, rfl⟩⟩
/-- Set number i of committee ρ. -/
def pick (G : Setup) (ρ i : ℕ) : Finset (Party G) := (small G ρ).toList.getD i ∅
theorem pick_mem (ρ i : ℕ) : pick G ρ i ∈ small G ρ := by
  unfold pick
  rw [List.getD_eq_getElem?_getD]
  rcases h : (small G ρ).toList[i]? with _ | s
  · exact mem_filter.2 ⟨empty_mem_powerset _, Nat.zero_le _⟩
  · exact mem_toList.1 (List.mem_of_getElem? h)
/-- The union of these sets over all committees. -/
def picked (G : Setup) (i : ℕ) : Finset (Party G) := {j | j ∈ pick G (G.committee j) i}
theorem members_picked (ρ i : ℕ) : G.members ρ ∩ picked G i = pick G ρ i := by
  ext j
  simp only [mem_inter, picked, Setup.members, mem_filter, mem_univ, true_and]
  refine ⟨fun ⟨e, h⟩ => e ▸ h, fun h => ?_⟩
  have e : G.committee j = ρ := (mem_filter.1 (mem_powerset.1 (mem_filter.1 (pick_mem ρ i)).1 h)).2
  exact ⟨e, e ▸ h⟩
theorem covers_picked : Covers (picked G) := by
  refine ⟨fun i ρ => members_picked ρ i ▸ (mem_filter.1 (pick_mem ρ i)).2, fun F hF ρ ne => ?_⟩
  have mem : G.members ρ ∩ F ∈ (small G ρ).toList := mem_toList.2 (mem_filter.2 ⟨mem_powerset.2 inter_subset_left, hF ρ⟩)
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 mem
  refine ⟨i, ((List.getElem?_eq_some_iff.1 hi).1.trans_eq (length_toList _)).trans_le (card_small ne), ?_⟩
  rw [members_picked, pick, List.getD_eq_getElem?_getD, hi]; rfl
end MoulinMajority.Adaptive.Apart
