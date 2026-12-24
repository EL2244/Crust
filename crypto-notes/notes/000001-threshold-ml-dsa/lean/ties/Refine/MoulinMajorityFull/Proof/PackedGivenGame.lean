import Refine.MoulinMajorityFull.Proof.PackedGivenCoordinator
import Refine.MoulinMajorityFull.Proof.PackedGivenMath
import Refine.MoulinMajorityFull.Proof.PackedGivenSplit
open Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Finset MoulinMajority Refine.MoulinMajorityFull
variable {G : Setup} {t : MoulinMajority.Task G}

theorem table_slice {K : Type} (T : ℕ → K) (N c k : ℕ) (h : c + k ≤ N) :
    (((List.range N).map T).drop c).take k = (List.range k).map fun s => T (c + s) := by
  apply List.ext_getElem (by simp; omega)
  intro s h1 h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]

theorem weightG_slotN (b : Bool) (n g s : ℕ) (hs : s < n) (e : ℕ) :
    weightG ((List.range n).map (fun s => ((slotAt s : ℕ) : ZMod P)) ++
      ((((holders t b).map G.point).rotate (g % (holders t b).length)).take t.f).map
      (Nat.cast : ℕ → ZMod P)) s (e : ZMod P) = slotWeight t b n g s e := by
  rw [weightG_split _ _ (by simpa using hs)]
  unfold slotWeight zeros
  simp only [List.length_map, List.length_range]
  congr 1
  · apply prod_congr rfl; intro r hr; simp at hr
    simp [List.getD_eq_getElem?_getD, hr.2, hs]
  · rw [← List.map_rotate, ← List.map_take, List.map_map, List.map_map, List.rotate_mod]
    congr 1; apply List.map_congr_left; intro z _
    simp [List.getD_eq_getElem?_getD, hs]

theorem weightG_slot (b : Bool) (g s : ℕ) (hs : s < t.slots) (e : ℕ) :
    weightG (slotsOf t ++ ((((holders t b).map G.point).rotate (g % (holders t b).length)).take t.f).map
      (Nat.cast : ℕ → ZMod P)) s (e : ZMod P) = slotWeight t b t.slots g s e := weightG_slotN b t.slots g s hs e

theorem given_wide_game (ht : Ok t) {j : Party G} (hj : j ∈ t.parties) {n : ℕ} (hn : n ≠ 2) (V : List Fp) :
    givenWide t ((holders t false).idxOf j) V = (gotAt t j n (false, false, V.length / t.slots)).map fun g =>
      givenPoint t false t.slots (fun s => V.getD (t.slots * g + s) 0) g j := by
  have hsc := seat_counts ht
  have hjS : j ∈ holders t false := by simp [holders]; exact hj
  have hp := List.idxOf_lt_length_of_mem hjS
  have e := List.getElem_idxOf hp
  have hm : (holders t false).length = #t.parties := by rw [seats_length]; simp
  set p := (holders t false).idxOf j with hpdef
  unfold givenWide pointsL gotAt
  simp only [if_neg hn]
  have hfilt : (List.range (V.length / t.slots)).filter (fun i => t.f ≤ turnPlace #t.parties p (0 + i)) =
      (List.range (V.length / t.slots)).filter (fun g => j ∈ ((holders t false).rotate g).drop t.f) := by
    apply List.filter_congr; intro g _
    rw [decide_eq_decide]; conv_rhs => rw [← e]
    rw [mem_rotate_drop (Packed.seats_nodup false) hp, hm, Nat.zero_add, not_lt]
  rw [hfilt]
  apply List.map_congr_left
  intro i hi
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
  have hk : 0 < t.slots := by omega
  have hz : t.f ≤ turnPlace #t.parties p i := by
    have := hi.2; conv at this => rw [← e]
    rw [mem_rotate_drop (Packed.seats_nodup false) hp, hm, not_lt] at this; exact this
  have hiV : t.slots * i + t.slots ≤ V.length := by
    have h1 := hi.1
    have : (i + 1) * t.slots ≤ V.length := by
      have := Nat.mul_le_mul_right t.slots (show i + 1 ≤ V.length / t.slots by omega)
      exact this.trans (Nat.div_mul_le_self _ _)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at this; exact this
  have hsl : (sPts t).length = #t.parties := sPts_length t
  have hmo : 0 < #t.parties := by omega
  have hpm : p < #t.parties := by omega
  have hc : t.slots * (#t.parties * (i % #t.parties) + p) + t.slots ≤ #t.parties * #t.parties * t.slots := by
    have h1 : #t.parties * (i % #t.parties) + p + 1 ≤ #t.parties * #t.parties := by
      have := Nat.mul_le_mul_left #t.parties (show i % #t.parties + 1 ≤ #t.parties from Nat.mod_lt _ hmo)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have := Nat.mul_le_mul_left t.slots h1
    rw [Nat.mul_add, Nat.mul_one] at this; rw [Nat.mul_comm (#t.parties * #t.parties)]; exact this
  rw [give_sum, weighL_eq, tableL_eq, hsl, show (slotsOf t).length = t.slots by simp [slotsOf], Nat.zero_add,
    table_slice _ _ _ _ hc]
  have l1 : ((V.drop (t.slots * i)).take t.slots).length = t.slots := by simp; omega
  rw [l1, List.length_map, List.length_range, Nat.min_self]
  apply sum_congr rfl
  intro s hs; simp only [mem_range] at hs
  congr 1
  · simp [List.getD_eq_getElem?_getD, List.getElem?_drop, hs]
  · rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map, List.getElem_range]
    obtain ⟨e1, e2, e3⟩ := tab_place (c := #t.parties) (w := t.slots) (g := i % #t.parties) hpm hs
    unfold tabEntry
    simp only [hsl, show (slotsOf t).length = t.slots by simp [slotsOf]]
    rw [e1, e2, e3, if_neg (by unfold turnPlace at hz ⊢; rw [Nat.mod_mod]; omega)]
    have hx : ((sPts t).getD p 0 : ℕ) = G.point j := by
      simp [sPts, List.getD_eq_getElem?_getD, hp]; exact congrArg G.point e
    rw [hx, show sPts t = (holders t false).map G.point from rfl, ← hm, weightG_slot false i s hs]

theorem given_kept_game (ht : Ok t) {j : Party G} (hj : j ∈ t.parties) {n : ℕ} (hn : n ≠ 2) (V : List Fp) :
    givenKept t ((holders t false).idxOf j) V = (gotAt t j n (true, false, V.length)).map fun g =>
      givenPoint t true 1 (fun _ => V.getD g 0) g j := by
  have hsc := seat_counts ht
  have hjS : j ∈ holders t false := by simp [holders]; exact hj
  set p := (holders t false).idxOf j with hpdef
  unfold givenKept
  split
  · rename_i hw
    have hjW := (signer_place t hjS).1.2 hw
    have hpW : (holders t true).idxOf j = p := (signer_place t hjS).2 hjW
    have hp0 := List.idxOf_lt_length_of_mem hjW
    have hp : p < (holders t true).length := hpW ▸ hp0
    have e : (holders t true)[p] = j := by have := List.getElem_idxOf hp0; simpa [hpW] using this
    have hwl : (holders t true).length = #t.signers := by rw [seats_length]; simp
    unfold pointsL gotAt
    simp only [if_neg hn, Nat.div_one]
    have hfilt : (List.range V.length).filter (fun i => t.f ≤ turnPlace #t.signers p (0 + i)) =
        (List.range V.length).filter (fun g => j ∈ ((holders t true).rotate g).drop t.f) := by
      apply List.filter_congr; intro g _
      rw [decide_eq_decide]; conv_rhs => rw [← e]
      rw [mem_rotate_drop (Packed.seats_nodup true) hp, hwl, Nat.zero_add, not_lt]
    rw [hfilt]
    apply List.map_congr_left
    intro i hi
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    have hz : t.f ≤ turnPlace #t.signers p i := by
      have := hi.2; conv at this => rw [← e]
      rw [mem_rotate_drop (Packed.seats_nodup true) hp, hwl, not_lt] at this; exact this
    have hwo : (wPts t).length = #t.signers := by simp [wPts, hwl]
    have hmo : 0 < #t.signers := by omega
    have hpm : p < #t.signers := by omega
    have hc : 1 * (#t.signers * (i % #t.signers) + p) + 1 ≤ #t.signers * #t.signers * 1 := by
      have := Nat.mul_le_mul_left #t.signers (show i % #t.signers + 1 ≤ #t.signers from Nat.mod_lt _ hmo)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    rw [give_sum, weighL_eq, tableL_eq, hwo, List.length_singleton, Nat.zero_add, table_slice _ _ _ _ hc]
    have l1 : ((V.drop (1 * i)).take 1).length = 1 := by simp; omega
    rw [l1, List.length_map, List.length_range, Nat.min_self]
    apply sum_congr rfl
    intro s hs; simp only [mem_range] at hs
    have hs0 : s = 0 := by omega
    subst hs0
    congr 1
    · simp [List.getD_eq_getElem?_getD, hi.1]
    · rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
      obtain ⟨e1, e2, e3⟩ := tab_place (c := #t.signers) (w := 1) (g := i % #t.signers) hpm (by omega)
      unfold tabEntry
      simp only [hwo, List.length_singleton]
      rw [e1, e2, e3, if_neg (by unfold turnPlace at hz ⊢; rw [Nat.mod_mod]; omega)]
      have hx : ((wPts t).getD p 0 : ℕ) = G.point j := by
        simp [wPts, List.getD_eq_getElem?_getD, hp]; exact congrArg G.point e
      have h0 : ([0] : List (ZMod P)) = (List.range 1).map (fun s => ((slotAt s : ℕ) : ZMod P)) := by
        simp [slotAt]
      rw [hx, h0, show wPts t = (holders t true).map G.point from rfl, ← hwl, weightG_slotN true 1 i 0 (by omega)]
  · rename_i hw
    have hjW : j ∉ holders t true := fun h => hw ((signer_place t hjS).1.1 h)
    rw [gotAt_off t hn _ hjW]; rfl
end Refine.MoulinMajorityFull.Packed
