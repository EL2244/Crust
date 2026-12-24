import Refine.MoulinMajorityFull.Proof.PackedDealRunGot2
import Refine.MoulinMajorityFull.Proof.PackedDealRunHeld
open Common Moulin MoulinMajority.Check MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem count_le_place (b : Bool) : (count t b).1 ≤ place t b 11 := by
  unfold place
  have := Finset.single_le_sum (f := fun e => gives t b e) (fun _ _ => Nat.zero_le _) (show 2 ∈ range 11 by simp)
  simpa [gives] using this

theorem points_fst (ht : Ok t) (b : Bool) {i : Party G} (hib : i ∈ holders t b) (o : PartyState G) (y : Bool → Vals)
    (own strm sums : ℕ → ZMod Moulin.P) {n : ℕ} (hn : n < (count t b).1)
    (hh : (o.received b i n).1 = if n ∈ gotAt t i 2 (b, false, (count t b).1) then (y b n).1 else 0)
    (hsums : ∀ k < (gotAt t i 2 (b, false, (count t b).1)).length,
      sums k = (y b ((gotAt t i 2 (b, false, (count t b).1)).getD k 0)).1)
    (hown : own (n / Packed.width t) = (Packed.poly t i o b (G.point i) (n / Packed.width t)).1)
    (hstrm : ∀ k' (hk' : k' < (othersS t false i).length), strm (ceilDiv (count t b).1 (Packed.width t) * k' + n / Packed.width t) =
      (nth ((o.streams ((othersS t false i)[k'])).2 (.point b)) (n / Packed.width t)).1) :
    (∑ k ∈ range (sPts t).length, (((sPts t).getD k 0 : ZMod Moulin.P) ^ (n % Packed.width t)) *
      (if (sPts t).getD k 0 = G.point i then own (n / Packed.width t) else
        strm (ceilDiv (count t b).1 (Packed.width t) * (if k < (sPts t).idxOf (G.point i) then k else k - 1) + n / Packed.width t))) +
    (if n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).1 (Packed.width t)) (G.point i) then
      sums ((((openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).1 (Packed.width t)) (G.point i)).filter
        (· < n / Packed.width t)).map (servedN (Packed.width t) (count t b).1)).sum + n % Packed.width t) else 0) =
    (Packed.points t i o b n).1 := by
  have hi : i ∈ t.parties := seats_sub b (List.mem_toFinset.2 hib)
  have hne : ∀ k' (hk' : k' < (othersS t false i).length), (othersS t false i)[k'] ≠ i := fun k' hk' =>
    by simpa using (List.mem_filter.1 (List.getElem_mem hk')).2
  rw [held_sum_fst ht hi (fun j => if j = i then Packed.poly t i o b (G.point i) else nth ((o.streams j).2 (.point b))) own strm _ n
    (by rw [if_pos rfl]; exact hown) (fun k' hk' => by rw [if_neg (hne k' hk')]; exact hstrm k' hk')]
  unfold Packed.points
  rw [if_pos hib]
  simp only [cut, Prod.fst_add, Pi.add_apply, if_pos (lt_of_lt_of_le hn (count_le_place b)), if_pos hn]
  rw [hh, add_comm]
  congr 1
  by_cases ho : n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).1 (Packed.width t)) (G.point i)
  · have hm := (got_mem ht b false (count t b).1 hib hn).2 ho
    rw [if_pos ho, if_pos hm]
    have hidx := got_index ht b false (count t b).1 hib hn ho
    have hlt : (((openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).1 (Packed.width t)) (G.point i)).filter
        (· < n / Packed.width t)).map (servedN (Packed.width t) (count t b).1)).sum + n % Packed.width t <
        (gotAt t i 2 (b, false, (count t b).1)).length := by
      rw [gotAt_blocks ht b false _ hib]
      refine blocks_lt _ _ (openD_pairwise ..) ho ?_
      have hw := width_pos ht
      have h1 := Nat.mod_lt n hw; have h2 := Nat.div_add_mod' n (Packed.width t)
      unfold servedN; split_ifs <;> omega
    rw [hsums _ hlt, hidx]
  · rw [if_neg ho, if_neg (fun hm => ho ((got_mem ht b false (count t b).1 hib hn).1 hm))]
theorem points_snd (ht : Ok t) (b : Bool) {i : Party G} (hib : i ∈ holders t b) (o : PartyState G) (y : Bool → Vals)
    (own strm sums : ℕ → ZMod q) {n : ℕ} (hn : n < (count t b).2)
    (hh : (o.received b i n).2 = if n ∈ gotAt t i 2 (b, true, (count t b).2) then (y b n).2 else 0)
    (hsums : ∀ k < (gotAt t i 2 (b, true, (count t b).2)).length,
      sums k = (y b ((gotAt t i 2 (b, true, (count t b).2)).getD k 0)).2)
    (hown : own (n / Packed.width t) = (Packed.poly t i o b (G.point i) (n / Packed.width t)).2)
    (hstrm : ∀ k' (hk' : k' < (othersS t false i).length), strm (ceilDiv (count t b).2 (Packed.width t) * k' + n / Packed.width t) =
      (nth ((o.streams ((othersS t false i)[k'])).2 (.point b)) (n / Packed.width t)).2) :
    (∑ k ∈ range (sPts t).length, (((sPts t).getD k 0 : ZMod q) ^ (n % Packed.width t)) *
      (if (sPts t).getD k 0 = G.point i then own (n / Packed.width t) else
        strm (ceilDiv (count t b).2 (Packed.width t) * (if k < (sPts t).idxOf (G.point i) then k else k - 1) + n / Packed.width t))) +
    (if n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).2 (Packed.width t)) (G.point i) then
      sums ((((openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).2 (Packed.width t)) (G.point i)).filter
        (· < n / Packed.width t)).map (servedN (Packed.width t) (count t b).2)).sum + n % Packed.width t) else 0) =
    (Packed.points t i o b n).2 := by
  have hi : i ∈ t.parties := seats_sub b (List.mem_toFinset.2 hib)
  have hne : ∀ k' (hk' : k' < (othersS t false i).length), (othersS t false i)[k'] ≠ i := fun k' hk' =>
    by simpa using (List.mem_filter.1 (List.getElem_mem hk')).2
  rw [held_sum_snd ht hi (fun j => if j = i then Packed.poly t i o b (G.point i) else nth ((o.streams j).2 (.point b))) own strm _ n
    (by rw [if_pos rfl]; exact hown) (fun k' hk' => by rw [if_neg (hne k' hk')]; exact hstrm k' hk')]
  unfold Packed.points
  rw [if_pos hib]
  simp only [cut, Prod.snd_add, Pi.add_apply, if_pos hn]
  rw [hh, add_comm]
  congr 1
  by_cases ho : n / Packed.width t ∈ openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).2 (Packed.width t)) (G.point i)
  · have hm := (got_mem ht b true (count t b).2 hib hn).2 ho
    rw [if_pos ho, if_pos hm]
    have hidx := got_index ht b true (count t b).2 hib hn ho
    have hlt : (((openD ((holders t b).map G.point) (degree t b) (ceilDiv (count t b).2 (Packed.width t)) (G.point i)).filter
        (· < n / Packed.width t)).map (servedN (Packed.width t) (count t b).2)).sum + n % Packed.width t <
        (gotAt t i 2 (b, true, (count t b).2)).length := by
      rw [gotAt_blocks ht b true _ hib]
      refine blocks_lt _ _ (openD_pairwise ..) ho ?_
      have hw := width_pos ht
      have h1 := Nat.mod_lt n hw; have h2 := Nat.div_add_mod' n (Packed.width t)
      unfold servedN; split_ifs <;> omega
    rw [hsums _ hlt, hidx]
  · rw [if_neg ho, if_neg (fun hm => ho ((got_mem ht b true (count t b).2 hib hn).1 hm))]
end Refine.MoulinMajorityFull.Packed
