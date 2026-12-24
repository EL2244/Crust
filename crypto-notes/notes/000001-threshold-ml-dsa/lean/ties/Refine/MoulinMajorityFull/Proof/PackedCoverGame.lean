import Refine.MoulinMajorityFull.Proof.DealMath
import Refine.MoulinMajorityFull.Proof.PackedCover
import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import MoulinMajority.Proof.Packed.AlgSeats
open Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G} {i : Party G} (o : PartyState G)

structure CoverIn (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (D : ℕ) (streams ties slots : List Fp) : Prop where
  (hstream : ∀ a < (holders t false).length - 1, ∀ g < D, streams.getD (D * a + g) 0 =
    (nth ((o.streams (((holders t false).erase i).getD a i)).1 (.deal false)) g).1)
  (hlong : ((holders t false).length - 1) * D ≤ streams.length)
  (hties : ∀ g < D, ∀ s < t.slots, ties.getD (t.slots * g + s) 0 = tie t i o g s)
  (hslots : slots = (List.range t.slots).map fun s => (slotAt s : Fp))

theorem parties_false (t : MoulinMajority.Task G) : holders t false = t.parties.sort (· ≤ ·) := by simp [holders]

theorem idxOf_point (ht : Ok t) (hi : i ∈ t.parties) :
    (sPts t).idxOf (G.point i) = (holders t false).idxOf i ∧ (holders t false).idxOf i < (holders t false).length := by
  have hS := Packed.seats_nodup (t := t) false
  have hmem : i ∈ holders t false := by rw [parties_false]; exact (Finset.mem_sort _).2 hi
  have hp := List.idxOf_lt_length_of_mem hmem
  refine ⟨?_, hp⟩
  have hinj := point_injOn_old ht
  have hn : (sPts t).Nodup := by
    unfold sPts
    refine hS.map_on fun a ha b hb e => hinj ?_ ?_ e
    · have := seats_sub (t := t) false; exact this (List.mem_toFinset.2 ha)
    · have := seats_sub (t := t) false; exact this (List.mem_toFinset.2 hb)
  have e : (sPts t)[(holders t false).idxOf i]'(by simp [sPts]; exact hp) = G.point i := by
    simp [sPts, List.getElem_idxOf]
  rw [← e, List.Nodup.idxOf_getElem hn]

theorem lagrL_sPts (ht : Ok t) (e : ℕ) :
    lagrL (numL (sPts t)) (e : Fp) = (holders t false).map fun a => (weight G.point t.parties a e).1 := by
  have hS := Packed.seats_nodup (t := t) false
  have hsub := seats_sub (t := t) false
  have h := lagrL_fst (holders t false) hS
    (fun a ha b hb h => point_injOn_old ht (hsub (List.mem_toFinset.2 ha)) (hsub (List.mem_toFinset.2 hb)) h)
    (fun j hj => (ht.setup.1 j).2) e
  rw [show (holders t false).toFinset = t.parties by rw [parties_false]; exact Finset.sort_toFinset _ _] at h
  exact h

theorem map_eraseIdx' {α β : Type} (l : List α) (f : α → β) (k : ℕ) : (l.map f).eraseIdx k = (l.eraseIdx k).map f := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.map_append, List.map_take, List.map_drop]

theorem partL_game (ht : Ok t) (hi : i ∈ t.parties) {D : ℕ} {streams ties slots : List Fp}
    (h : CoverIn t i o D streams ties slots) {g : ℕ} (hg : g < D) (e : ℕ) :
    partL (numL (sPts t)) ((sPts t).idxOf (G.point i)) D streams (e : Fp) g =
      ∑ j ∈ t.parties.erase i, (weight G.point t.parties j e).1 * (nth ((o.streams j).1 (.deal false)) g).1 := by
  obtain ⟨hidx, hp⟩ := idxOf_point ht hi
  have hS := Packed.seats_nodup (t := t) false
  have hmem : i ∈ holders t false := by rw [parties_false]; exact (Finset.mem_sort _).2 hi
  have hlen : (numL (sPts t) : List Fp).length = (holders t false).length := by simp [numL, sPts]
  have hel : (holders t false).eraseIdx ((holders t false).idxOf i) = (holders t false).erase i := by
    have := List.Nodup.erase_getElem hS ((holders t false).idxOf i) hp
    rw [List.getElem_idxOf] at this; exact this.symm
  have hD : 0 < D := by omega
  have hlE : ((holders t false).erase i).length = (holders t false).length - 1 := List.length_erase_of_mem hmem
  have hcol : colL (streams.take (((holders t false).length - 1) * D)) D g =
      ((holders t false).erase i).map fun j => (nth ((o.streams j).1 (.deal false)) g).1 := by
    have htl : (streams.take (((holders t false).length - 1) * D)).length = ((holders t false).length - 1) * D := by
      rw [List.length_take]; exact Nat.min_eq_left h.hlong
    apply List.ext_getElem
    · simp only [colL, List.length_map, List.length_range, htl, Nat.mul_div_cancel _ hD, hlE]
    · intro a h1 h2
      simp only [colL, List.getElem_map, List.getElem_range]
      have ha : a < (holders t false).length - 1 := by simpa [hlE] using h2
      have hlt : D * a + g < ((holders t false).length - 1) * D := by
        have : (a + 1) * D ≤ ((holders t false).length - 1) * D := Nat.mul_le_mul_right _ ha
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm a D] at this; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt, ← List.getD_eq_getElem?_getD, h.hstream a ha g hg,
        List.getD_eq_getElem _ _ (by omega)]
  have hfin : ((holders t false).erase i).toFinset = t.parties.erase i := by
    ext j
    rw [List.mem_toFinset, List.Nodup.mem_erase_iff hS, Finset.mem_erase, parties_false, Finset.mem_sort]
  unfold partL
  rw [lagrL_sPts ht e, hidx, hlen, map_eraseIdx', hel, hcol,
    weighL_map_map _ (hS.sublist (List.erase_sublist)), hfin]

theorem ownL_game (ht : Ok t) (hi : i ∈ t.parties) {D : ℕ} {streams ties slots : List Fp}
    (h : CoverIn t i o D streams ties slots) {g : ℕ} (hg : g < D) :
    ownL (numL (sPts t)) ((sPts t).idxOf (G.point i)) t.slots D streams ties slots g = (cover t i o i g).1 := by
  obtain ⟨hidx, hp⟩ := idxOf_point ht hi
  have hk := (seat_counts ht).2.1
  have hs0 : slots.getD 0 0 = ((0 : ℕ) : Fp) := by
    rw [h.hslots, List.getD_eq_getElem _ _ (by simp; omega)]; simp [slotAt]
  have hw : (lagrL (numL (sPts t)) ((0 : ℕ) : Fp)).getD ((sPts t).idxOf (G.point i)) 0 = (weight G.point t.parties i 0).1 := by
    rw [lagrL_sPts ht 0, hidx, List.getD_eq_getElem _ _ (by simpa using hp)]; simp [List.getElem_idxOf]
  have ht0 : ties.getD (t.slots * g) 0 = tie t i o g 0 := by simpa using h.hties g hg 0 (by omega)
  unfold ownL
  rw [hs0, partL_game o ht hi h hg 0, hw, ht0]
  simp only [cover]
  simp [weightIn, hi, ofP, Finset.sum_apply, Prod.fst_sum]

theorem toldCL_game (ht : Ok t) (hi : i ∈ t.parties) {D : ℕ} {streams ties slots : List Fp}
    (h : CoverIn t i o D streams ties slots) (hD : D = coverDealings t) {n : ℕ} (hn : n < (t.slots - 1) * D) :
    toldCL (numL (sPts t)) ((sPts t).idxOf (G.point i)) t.slots D streams ties slots n = (toldCovers t i o n).1 := by
  obtain ⟨hidx, hp⟩ := idxOf_point ht hi
  have hk := (seat_counts ht).2.1
  have hk1 : 0 < t.slots - 1 := by omega
  have hg : n / (t.slots - 1) < D := by rw [Nat.div_lt_iff_lt_mul hk1, Nat.mul_comm]; exact hn
  have hs : n % (t.slots - 1) + 1 < t.slots := by have := Nat.mod_lt n hk1; omega
  have hsl : slots.getD (n % (t.slots - 1) + 1) 0 = ((slotAt (n % (t.slots - 1) + 1) : ℕ) : Fp) := by
    rw [h.hslots, List.getD_eq_getElem _ _ (by simp; omega)]; simp
  have hw : ∀ e : ℕ, (lagrL (numL (sPts t)) (e : Fp)).getD ((sPts t).idxOf (G.point i)) 0 = (weight G.point t.parties i e).1 := by
    intro e; rw [lagrL_sPts ht e, hidx, List.getD_eq_getElem _ _ (by simpa using hp)]; simp [List.getElem_idxOf]
  have hts := h.hties _ hg _ hs
  unfold toldCL
  simp only []
  rw [hsl, partL_game o ht hi h hg, hw, ownL_game o ht hi h hg, hts]
  have hn' : n < (t.slots - 1) * coverDealings t := hD ▸ hn
  simp only [toldCovers, cut, ofP, if_pos hn']
  unfold through
  rw [Finset.sum_apply, Prod.fst_sum, ← Finset.add_sum_erase _ _ hi]
  simp only [Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
  have hz : ∀ j ∈ t.parties.erase i, (weight G.point t.parties j (slotAt (n % (t.slots - 1) + 1))).1 * (cover t i o j (n / (t.slots - 1))).1 =
      (weight G.point t.parties j (slotAt (n % (t.slots - 1) + 1))).1 * (nth ((o.streams j).1 (.deal false)) (n / (t.slots - 1))).1 := by
    intro j hj; simp [cover, (Finset.mem_erase.1 hj).1]
  rw [Finset.sum_congr rfl hz]
  ring
end Refine.MoulinMajorityFull.Packed
