import Refine.MoulinMajorityFull.Proof.PackedDealRunGot
import Refine.MoulinMajorityFull.Proof.PackedDealRunPoly
open MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority MoulinMajority.Packed
variable {G : Setup} {t : MoulinMajority.Task G}

theorem gotAt_blocks (ht : Ok t) (b q : Bool) (c : ℕ) {j : Party G} (hj : j ∈ holders t b) :
    gotAt t j 2 (b, q, c) = (openD ((holders t b).map G.point) (degree t b) (ceilDiv c (Packed.width t)) (G.point j)).flatMap
      (fun g => (List.range (servedN (Packed.width t) c g)).map (fun r => g * Packed.width t + r)) := by
  have hw := width_pos ht
  have hjo : j ∈ t.parties := seats_sub b (List.mem_toFinset.2 hj)
  unfold gotAt
  simp only [if_true]
  rw [range_filter_blocks hw c (fun g => decide (j ∈ openParties t b g))]
  unfold openD
  rw [if_pos (List.mem_map_of_mem hj)]
  congr 1
  apply List.filter_congr
  intro g _
  rw [decide_eq_decide, List.length_map, runIdxOf_map_point ht (fun j' hj' => seats_sub b (List.mem_toFinset.2 hj')) hjo]
  have hp := List.idxOf_lt_length_of_mem hj
  have e := mem_rotate_take (Packed.seats_nodup b) hp g ((holders t b).length - degree t b - 1)
  rw [List.getElem_idxOf] at e
  rw [opened_rfl]; exact e

theorem openD_pairwise (ss : List ℕ) (dg D s : ℕ) : (openD ss dg D s).Pairwise (· < ·) := by
  unfold openD; split
  · exact (List.pairwise_lt_range).filter _
  · exact .nil

theorem got_index (ht : Ok t) (b q : Bool) (c : ℕ) {j : Party G} (hj : j ∈ holders t b) {n : ℕ} (hn : n < c)
    (ho : n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv c (Packed.width t)) (G.point j)) :
    (gotAt t j 2 (b, q, c)).getD ((((openD ((holders t b).map G.point) (degree t b) (ceilDiv c (Packed.width t)) (G.point j)).filter
      (· < n / Packed.width t)).map (servedN (Packed.width t) c)).sum + n % Packed.width t) 0 = n := by
  have hw := width_pos ht
  rw [gotAt_blocks ht b q c hj, blocks_getD _ _ (openD_pairwise ..) ho]
  · exact Nat.div_add_mod' n _
  · have h1 := Nat.mod_lt n hw; have h2 := Nat.div_add_mod' n (Packed.width t)
    unfold servedN; split_ifs <;> omega

theorem got_mem (ht : Ok t) (b q : Bool) (c : ℕ) {j : Party G} (hj : j ∈ holders t b) {n : ℕ} (hn : n < c) :
    n ∈ gotAt t j 2 (b, q, c) ↔
      n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv c (Packed.width t)) (G.point j) := by
  have hw := width_pos ht
  rw [gotAt_blocks ht b q c hj]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨g, hg, r, hr, rfl⟩
    have hrw : r < Packed.width t := lt_of_lt_of_le hr (by unfold servedN; split_ifs <;> omega)
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hrw, Nat.zero_add]
  · intro ho
    refine ⟨_, ho, n % Packed.width t, ?_, Nat.div_add_mod' n _⟩
    have h1 := Nat.mod_lt n hw; have h2 := Nat.div_add_mod' n (Packed.width t)
    unfold servedN; split_ifs <;> omega
end Refine.MoulinMajorityFull.Packed
