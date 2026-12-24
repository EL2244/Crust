import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.PackedDealCount
import Refine.MoulinMajorityFull.Proof.PackedDealRunPoly
open Common Moulin MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem point_mem_iff (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) :
    G.point i ∈ (holders t b).map G.point ↔ i ∈ holders t b := by
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := List.mem_map.1 h
    rwa [point_injOn_old ht (seats_sub b (List.mem_toFinset.2 hj)) hi e] at hj
  · exact fun h => List.mem_map_of_mem h

theorem tell_poly_fst (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (D : ℕ) (rows : ℕ → ℕ → ZMod Moulin.P)
    (hrows : ∀ k (hk : k < (othersS t b i).length), ∀ g < D, rows k g = (nth ((o.streams ((othersS t b i)[k])).1 (.point b)) g).1)
    {g : ℕ} (hg : g < D) (x : ℕ) :
    polyZ ((holders t b).map G.point) (degree t b) (G.point i) rows g (x : ZMod Moulin.P) = (Packed.poly t i o b x g).1 := by
  rw [polyZ_parties ht b hi (fun j g => (nth ((o.streams j).1 (.point b)) g).1) rows g
    (fun k hk => by rw [hrows k hk g hg, List.getD_eq_getElem _ _ hk]) (x : ZMod Moulin.P), (poly_lagZ b i o x g).1]

theorem tell_poly_snd (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (D : ℕ) (rows : ℕ → ℕ → ZMod q)
    (hrows : ∀ k (hk : k < (othersS t b i).length), ∀ g < D, rows k g = (nth ((o.streams ((othersS t b i)[k])).1 (.point b)) g).2)
    {g : ℕ} (hg : g < D) (x : ℕ) :
    polyZ ((holders t b).map G.point) (degree t b) (G.point i) rows g (x : ZMod q) = (Packed.poly t i o b x g).2 := by
  rw [polyZ_parties ht b hi (fun j g => (nth ((o.streams j).1 (.point b)) g).2) rows g
    (fun k hk => by rw [hrows k hk g hg, List.getD_eq_getElem _ _ hk]) (x : ZMod q), (poly_lagZ b i o x g).2]

theorem own_point_cast {m : ℕ} (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) :
    (if G.point i ∈ (holders t b).map G.point then (G.point i : ZMod m) else 0) =
      ((if i ∈ holders t b then G.point i else 0 : ℕ) : ZMod m) := by
  by_cases h : i ∈ holders t b
  · rw [if_pos ((point_mem_iff ht b hi).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((point_mem_iff ht b hi).1 h')), if_neg h]; simp

theorem entries_fst (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (rows : ℕ → ℕ → ZMod Moulin.P)
    (hrows : ∀ k (hk : k < (othersS t b i).length), ∀ g < ceilDiv (count t b).1 (Packed.width t),
      rows k g = (nth ((o.streams ((othersS t b i)[k])).1 (.point b)) g).1) :
    entriesZ ((holders t b).map G.point) (degree t b) (G.point i) (ceilDiv (count t b).1 (Packed.width t)) rows =
      (toldAt t i (b, false, (count t b).1)).map fun y => (entry t i o b y.1 y.2).1 := by
  unfold entriesZ toldAt
  dsimp only
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  have hjo : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 hj)
  simp only [toldN_point ht b hi, List.map_map]
  have hfilt : (List.range (ceilDiv (count t b).1 (Packed.width t))).filter (fun g => decide (G.point j ∈ (toldParties t b i g).map G.point)) =
      (List.range (ceilDiv (count t b).1 (Packed.width t))).filter (fun g => decide (j ∈ toldParties t b i g)) := by
    apply List.filter_congr; intro g _
    rw [decide_eq_decide]
    constructor
    · intro h
      obtain ⟨j', hj', e⟩ := List.mem_map.1 h
      have : j' ∈ t.parties := seats_sub b (List.mem_toFinset.2 (List.mem_rotate.1 (List.mem_of_mem_take (told_sub b i g hj'))))
      rwa [point_injOn_old ht this hjo e] at hj'
    · exact fun h => List.mem_map_of_mem h
  rw [hfilt]
  refine List.map_congr_left fun g hg => ?_
  obtain ⟨hgr, hgt⟩ := List.mem_filter.1 hg
  have hgD := List.mem_range.1 hgr
  have hjt : j ∈ toldParties t b i g := of_decide_eq_true hgt
  have hjos : j ∈ othersS t b i := by
    refine List.mem_filter.2 ⟨hj, ?_⟩
    have : j ≠ i := by
      intro e; subst e
      unfold toldParties at hjt; dsimp only at hjt
      rw [if_neg (not_not.2 hj)] at hjt
      by_cases h2 : j ∈ openParties t b g
      · rw [if_pos h2] at hjt; exact ((opened_nodup t b g).mem_erase_iff.1 hjt).1 rfl
      · rw [if_neg h2] at hjt; exact h2 (List.mem_of_mem_tail hjt)
    simpa using this
  have hidx : ((othersS t b i).map G.point).idxOf (G.point j) = (othersS t b i).idxOf j :=
    runIdxOf_map_point ht (fun j' hj' => seats_sub b (List.mem_toFinset.2 (List.mem_of_mem_filter hj'))) hjo
  simp only [Function.comp]
  rw [othersN_point ht b hi, hidx, hrows _ (List.idxOf_lt_length_of_mem hjos) g hgD, List.getElem_idxOf,
    tell_poly_fst ht b hi o (ceilDiv (count t b).1 (Packed.width t)) rows hrows hgD (G.point j)]
  simp [entry, cut, hgD, hjt]
theorem entries_snd (ht : Ok t) (b : Bool) {i : Party G} (hi : i ∈ t.parties) (o : PartyState G) (rows : ℕ → ℕ → ZMod q)
    (hrows : ∀ k (hk : k < (othersS t b i).length), ∀ g < ceilDiv (count t b).2 (Packed.width t),
      rows k g = (nth ((o.streams ((othersS t b i)[k])).1 (.point b)) g).2) :
    entriesZ ((holders t b).map G.point) (degree t b) (G.point i) (ceilDiv (count t b).2 (Packed.width t)) rows =
      (toldAt t i (b, true, (count t b).2)).map fun y => (entry t i o b y.1 y.2).2 := by
  unfold entriesZ toldAt
  dsimp only
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun j hj => ?_
  have hjo : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 hj)
  simp only [toldN_point ht b hi, List.map_map]
  have hfilt : (List.range (ceilDiv (count t b).2 (Packed.width t))).filter (fun g => decide (G.point j ∈ (toldParties t b i g).map G.point)) =
      (List.range (ceilDiv (count t b).2 (Packed.width t))).filter (fun g => decide (j ∈ toldParties t b i g)) := by
    apply List.filter_congr; intro g _
    rw [decide_eq_decide]
    constructor
    · intro h
      obtain ⟨j', hj', e⟩ := List.mem_map.1 h
      have : j' ∈ t.parties := seats_sub b (List.mem_toFinset.2 (List.mem_rotate.1 (List.mem_of_mem_take (told_sub b i g hj'))))
      rwa [point_injOn_old ht this hjo e] at hj'
    · exact fun h => List.mem_map_of_mem h
  rw [hfilt]
  refine List.map_congr_left fun g hg => ?_
  obtain ⟨hgr, hgt⟩ := List.mem_filter.1 hg
  have hgD := List.mem_range.1 hgr
  have hjt : j ∈ toldParties t b i g := of_decide_eq_true hgt
  have hjos : j ∈ othersS t b i := by
    refine List.mem_filter.2 ⟨hj, ?_⟩
    have : j ≠ i := by
      intro e; subst e
      unfold toldParties at hjt; dsimp only at hjt
      rw [if_neg (not_not.2 hj)] at hjt
      by_cases h2 : j ∈ openParties t b g
      · rw [if_pos h2] at hjt; exact ((opened_nodup t b g).mem_erase_iff.1 hjt).1 rfl
      · rw [if_neg h2] at hjt; exact h2 (List.mem_of_mem_tail hjt)
    simpa using this
  have hidx : ((othersS t b i).map G.point).idxOf (G.point j) = (othersS t b i).idxOf j :=
    runIdxOf_map_point ht (fun j' hj' => seats_sub b (List.mem_toFinset.2 (List.mem_of_mem_filter hj'))) hjo
  simp only [Function.comp]
  rw [othersN_point ht b hi, hidx, hrows _ (List.idxOf_lt_length_of_mem hjos) g hgD, List.getElem_idxOf,
    tell_poly_snd ht b hi o (ceilDiv (count t b).2 (Packed.width t)) rows hrows hgD (G.point j)]
  simp [entry, cut, hgD, hjt]
end Refine.MoulinMajorityFull.Packed
