import Refine.MoulinMajorityFull.Proof.PackedDealRunPrep
import Refine.MoulinMajorityFull.Proof.PackedDealSum
open Common Moulin MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinMajority.Task G}

theorem runListSumRange {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) (d : α) :
    (l.map f).sum = ∑ k ∈ range l.length, f (l.getD k d) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']; simp; exact add_comm _ _

theorem others_at {i : Party G} (k : ℕ) (hk : k < t.partyList.length) (hne : k ≠ t.partyList.idxOf i) :
    (othersS t false i).getD (if k < t.partyList.idxOf i then k else k - 1) i = t.partyList[k] := by
  have hn : t.partyList.Nodup := Finset.sort_nodup _ _
  rw [show othersS t false i = t.partyList.erase i from othersS_erase false i, List.erase_eq_eraseIdx_of_idxOf rfl,
    List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
  by_cases h1 : k < t.partyList.idxOf i
  · rw [if_pos h1, if_pos h1, List.getElem?_eq_getElem hk]; rfl
  · rw [if_neg h1, if_neg (show ¬ (k - 1 < t.partyList.idxOf i) by omega), show k - 1 + 1 = k by omega, List.getElem?_eq_getElem hk]; rfl

theorem held_sum_fst (ht : Ok t) {i : Party G} (hi : i ∈ t.parties) (got : Party G → Vals) (own strm : ℕ → ZMod Moulin.P) (D n : ℕ)
    (hown : own (n / Packed.width t) = (got i (n / Packed.width t)).1)
    (hstrm : ∀ k' (hk' : k' < (othersS t false i).length), strm (D * k' + n / Packed.width t) =
      (got ((othersS t false i)[k']) (n / Packed.width t)).1) :
    (∑ k ∈ range (sPts t).length, (((sPts t).getD k 0 : ZMod Moulin.P) ^ (n % Packed.width t)) *
      (if (sPts t).getD k 0 = G.point i then own (n / Packed.width t) else
        strm (D * (if k < (sPts t).idxOf (G.point i) then k else k - 1) + n / Packed.width t))) =
    (outputs t got n).1 := by
  have hn : t.partyList.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ k (hk : k < t.partyList.length), t.partyList[k] ∈ t.parties := fun k hk => (Finset.mem_sort _).1 (List.getElem_mem hk)
  have hidx : (sPts t).idxOf (G.point i) = t.partyList.idxOf i :=
    runIdxOf_map_point ht (fun j hj => (Finset.mem_sort _).1 hj) hi
  have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
  rw [outputs_fst, runListSumRange _ _ i, hsl]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hsp : (sPts t).getD k 0 = G.point (t.partyList.getD k i) := by
    simp only [sPts, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (show k < (holders t false).length by simpa [holders, Task.partyList] using hk')]
    rw [List.getElem?_eq_getElem hk']; rfl
  rw [hsp, hidx, twin_pow_fst, List.getD_eq_getElem _ _ hk']
  by_cases he : t.partyList[k] = i
  · rw [if_pos (by rw [he]), hown, he]
  · have hpt : G.point t.partyList[k] ≠ G.point i := fun e => he (point_injOn_old ht (hmem k hk') hi e)
    have hkp : k ≠ t.partyList.idxOf i := fun e => he (by subst e; exact List.getElem_idxOf _)
    rw [if_neg hpt]
    have hoth := others_at (i := i) k hk' hkp
    have hlt : (if k < t.partyList.idxOf i then k else k - 1) < (othersS t false i).length := by
      rw [othersS_length false (by simp [holders, hi])]
      have := List.idxOf_lt_length_of_mem (show i ∈ t.partyList by simpa [Task.partyList] using hi)
      simp only [seats_length, if_false, Bool.false_eq_true]
      have hol : t.partyList.length = #t.parties := by simp [Task.partyList]
      split_ifs <;> omega
    rw [hstrm _ hlt, ← List.getD_eq_getElem _ i hlt, hoth]
theorem held_sum_snd (ht : Ok t) {i : Party G} (hi : i ∈ t.parties) (got : Party G → Vals) (own strm : ℕ → ZMod q) (D n : ℕ)
    (hown : own (n / Packed.width t) = (got i (n / Packed.width t)).2)
    (hstrm : ∀ k' (hk' : k' < (othersS t false i).length), strm (D * k' + n / Packed.width t) =
      (got ((othersS t false i)[k']) (n / Packed.width t)).2) :
    (∑ k ∈ range (sPts t).length, (((sPts t).getD k 0 : ZMod q) ^ (n % Packed.width t)) *
      (if (sPts t).getD k 0 = G.point i then own (n / Packed.width t) else
        strm (D * (if k < (sPts t).idxOf (G.point i) then k else k - 1) + n / Packed.width t))) =
    (outputs t got n).2 := by
  have hn : t.partyList.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ k (hk : k < t.partyList.length), t.partyList[k] ∈ t.parties := fun k hk => (Finset.mem_sort _).1 (List.getElem_mem hk)
  have hidx : (sPts t).idxOf (G.point i) = t.partyList.idxOf i :=
    runIdxOf_map_point ht (fun j hj => (Finset.mem_sort _).1 hj) hi
  have hsl : (sPts t).length = t.partyList.length := by simp [sPts, holders, Task.partyList]
  rw [outputs_snd, runListSumRange _ _ i, hsl]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hsp : (sPts t).getD k 0 = G.point (t.partyList.getD k i) := by
    simp only [sPts, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (show k < (holders t false).length by simpa [holders, Task.partyList] using hk')]
    rw [List.getElem?_eq_getElem hk']; rfl
  rw [hsp, hidx, twin_pow_snd, List.getD_eq_getElem _ _ hk']
  by_cases he : t.partyList[k] = i
  · rw [if_pos (by rw [he]), hown, he]
  · have hpt : G.point t.partyList[k] ≠ G.point i := fun e => he (point_injOn_old ht (hmem k hk') hi e)
    have hkp : k ≠ t.partyList.idxOf i := fun e => he (by subst e; exact List.getElem_idxOf _)
    rw [if_neg hpt]
    have hoth := others_at (i := i) k hk' hkp
    have hlt : (if k < t.partyList.idxOf i then k else k - 1) < (othersS t false i).length := by
      rw [othersS_length false (by simp [holders, hi])]
      have := List.idxOf_lt_length_of_mem (show i ∈ t.partyList by simpa [Task.partyList] using hi)
      simp only [seats_length, if_false, Bool.false_eq_true]
      have hol : t.partyList.length = #t.parties := by simp [Task.partyList]
      split_ifs <;> omega
    rw [hstrm _ hlt, ← List.getD_eq_getElem _ i hlt, hoth]
end Refine.MoulinMajorityFull.Packed
