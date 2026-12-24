import CoordinatorProg.RDef
import MoulinProg.SBase
/-! Positions and sizes. -/
namespace Threshold.RPf
open E2E hiding Vec Head PartySlot
open MM hiding upd
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.JPf Threshold.JCode Threshold.Code Classical
open Threshold.Pf (Coefs IsA IsC Tern)
variable (O : Oracle) {o : Ops} {s : Sheet} {h : PartySlot} {pub sec hd st cb pc ks sig a b m x out : Vec} {i u j k l : Nat}

theorem rb_erase : ∀ (l : List Place) (_ : l.Nodup) (i : Nat) (hi : i < l.length), l.filter (· ≠ l[i]) = l.eraseIdx i
  | a :: l, n, 0, _ => by
    rw [List.getElem_cons_zero, List.filter_cons_of_neg (by simp), List.eraseIdx_cons_zero]
    exact List.filter_eq_self.2 fun x m => decide_eq_true fun e => (List.nodup_cons.1 n).1 (e ▸ m)
  | a :: l, n, i + 1, hi => by
    have hi' : i < l.length := by simpa using hi
    have ne : a ≠ l[i] := fun e => (List.nodup_cons.1 n).1 (e ▸ List.getElem_mem hi')
    rw [List.getElem_cons_succ, List.filter_cons_of_pos (by simpa using ne), List.eraseIdx_cons_succ, rb_erase l (List.nodup_cons.1 n).2 i hi']
theorem rb_encResps {lk : Nat} (h : lk < 64) : ∀ g, ((List.range g).map fun u => if lk.testBit u then 5440 else 64).sum ≤ 64 * g + 5376 * min g 6
  | 0 => Nat.le_refl _
  | g + 1 => by
    have := rb_encResps h g
    rw [sum_range_succ]
    split
    · next c =>
      have : g < 6 := Classical.byContradiction fun n => by
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by decide) (show 6 ≤ g by omega)))] at c; cases c
      omega
    · omega
theorem rb_step {y u c : Nat} (h : y ≤ 51308 + 5440 * u) (m : c < 2) : y + 64 + 5376 * c ≤ 51308 + 5440 * (u + 1) := by
  rw [Nat.mul_succ]; omega
theorem rb_last {α : Type} (d : α) : ∀ (l : List α) (a : α), (a :: l).getD l.length d = l.getLastD a
  | [], _ => rfl
  | b :: l, _ => by rw [List.length_cons, List.getD_cons_succ, rb_last d l b, List.getLastD_cons]
section
variable (H : Hd o s hd)
include H
theorem Hd.mem (hu : u < s.S.length) : s.at u ∈ s.S ∧ (s.at u).val < 128 ∧ s.at u = s.S[u] := by
  have e : s.at u = s.S[u] := by rw [Sheet.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]; rfl
  have m : s.at u ∈ s.S := e ▸ List.getElem_mem hu
  exact ⟨m, H.sorted.2 _ m, e⟩
theorem Hd.inj (hu : u < s.S.length) (hi : i < s.S.length) : s.at u = s.at i ↔ u = i := by
  rw [(H.mem hu).2.2, (H.mem hi).2.2]
  exact List.getElem_inj (H.sorted.1.imp fun x => Fin.ne_of_lt x)
theorem Hd.pos {v : Place} (hv : v ∈ s.S) : ∃ u, u < s.S.length ∧ v = s.at u := by
  obtain ⟨u, hu, e⟩ := List.getElem_of_mem hv
  exact ⟨u, hu, by rw [(H.mem hu).2.2, e]⟩
theorem Hd.far (hu : s.S.length ≤ u) : s.at u ∉ s.S := by
  intro m
  have := H.sorted.2 _ m
  rw [Sheet.at, List.getD_eq_getElem?_getD, List.getElem?_eq_none hu] at this
  exact absurd this (by decide)
theorem Hd.nodup : s.S.Nodup ∧ Distinct ptP s.S ∧ Distinct ptQ s.S := by
  have n : s.S.Nodup := H.sorted.1.imp fun x => Fin.ne_of_lt x
  exact ⟨n, placePt_distinct (by decide) n (.inl H.sorted.2), placePt_distinct (by decide) n (.inl H.sorted.2)⟩
/-- The first u + 1 holders. -/
theorem Hd.take (hu : u < s.S.length) : s.S.take (u + 1) = s.S.take u ++ [s.at u] := by
  rw [(H.mem hu).2.2, List.take_add_one, List.getElem?_eq_getElem hu]; rfl
theorem Hd.pt (hu : u < s.S.length) : (ptP (s.at u)).val = rd hd (384 + u) + 1 ∧ (ptQ (s.at u)).val = rd hd (384 + u) + 1 ∧
    ptP (s.at u) ≠ 0 ∧ ptQ (s.at u) ≠ 0 := by
  have l := (H.mem hu).2.1
  rw [H.place u hu]
  refine ⟨?_, ?_, placePt_ne (by decide) _, placePt_ne (by decide) _⟩
  · rw [ptP, placePt, Nat.mod_eq_of_lt l]; exact val_nat (Nat.lt_of_le_of_lt (show _ ≤ 128 by omega) (by decide))
  · rw [ptQ, placePt, Nat.mod_eq_of_lt l]; exact val_nat (Nat.lt_of_le_of_lt (show _ ≤ 128 by omega) (by decide))
theorem Hd.peer (hu : u < s.S.length) (hi : i < s.S.length) : (s.at u ∈ s.peers (s.at i) ↔ u ≠ i) ∧ (s.peers (s.at i)).length = s.S.length - 1 := by
  refine ⟨by rw [Sheet.peers, List.mem_filter, decide_eq_true_iff, Ne, H.inj hu hi]; exact and_iff_right (H.mem hu).1, ?_⟩
  rw [Sheet.peers, (H.mem hi).2.2, rb_erase _ H.nodup.1 i hi, List.length_eraseIdx, if_pos hi]
theorem Hd.slot (hu : u < s.S.length) (hi : i < s.S.length) (ne : u ≠ i) : s.slot (s.at i) (s.at u) = if i < u then u - 1 else u := by
  have n := H.nodup.1
  rw [Sheet.slot, Sheet.peers, (H.mem hi).2.2, (H.mem hu).2.2, rb_erase _ n i hi]
  have l : (if i < u then u - 1 else u) < (s.S.eraseIdx i).length := by rw [List.length_eraseIdx, if_pos hi]; split <;> omega
  have e : s.S[u] = (s.S.eraseIdx i)[if i < u then u - 1 else u] := by
    rw [List.getElem_eraseIdx]
    by_cases c : i < u
    · rw [dif_neg (by rw [if_pos c]; omega)]; exact getElem_congr rfl (by rw [if_pos c]; omega) _
    · rw [dif_pos (by rw [if_neg c]; omega)]; exact getElem_congr rfl (by rw [if_neg c]) _
  rw [e]
  exact (n.sublist (List.eraseIdx_sublist ..)).idxOf_getElem _ l
theorem Hd.sizes : 11 + 10 * (s.S.length - 1) ≤ s.part ∧ s.part ≤ 3791 ∧ lenP s.part ≤ 17060 ∧ (∀ k, 1 ≤ s.len k ∧ s.len k ≤ 10 ∧ s.len k ≤ cap s k) ∧
    (∀ j, j ≤ 3 → s.partAt j ≤ 51308) ∧ ∀ lk g, lk < 64 → g ≤ 8 → lenP s.part ≤ s.encRespAt lk g ∧ s.encRespAt lk g ≤ 84076 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.ok
  have p1 : s.part ≤ 3791 := by unfold Sheet.part; omega
  have p2 : lenP s.part ≤ 17060 := by unfold lenP; omega
  have p3 : ∀ j, j ≤ 3 → lenP s.part ≤ s.partAt j ∧ s.partAt j ≤ 51308 := fun j hj => by
    have := Nat.mul_le_mul_left (64 + lenP s.part) (show j - 1 ≤ 2 by omega)
    unfold Sheet.partAt; omega
  refine ⟨by unfold Sheet.part; omega, p1, p2, fun k => ?_, fun j hj => (p3 j hj).2, fun lk g h1 h2 => ?_⟩
  · unfold cap Sheet.len Sheet.part
    split
    · split <;> omega
    · split <;> split <;> omega
  · have := rb_encResps h1 g
    have := p3 _ a5
    unfold Sheet.encRespAt; omega
theorem Hd.masks : inMask (slice hd 16 16).toList 0 = inMask s.ms 0 ∧ inMask (slice hd 32 16).toList 0 = inMask s.ms 16 := by
  exact ⟨mask_slice (z := 0) H.ms.2 (by have := H.ms.1; omega), mask_slice (z := 16) H.ms.2 (by have := H.ms.1; omega)⟩
theorem part_spec : r_part.Does O [] [hd] fun r _ => r = s.part := by
  have sz := H.size
  have bh := H.bnd
  obtain ⟨-, -, n2, -, n4, n5, -⟩ := H.nums
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.ok
  vc_start; vc
  unfold Sheet.part; omega
theorem partat_spec (hj : 1 ≤ j ∧ j ≤ 3) : r_partat.Does O [j] [hd] fun r _ => r = s.partAt j := by
  have sz := H.size
  obtain ⟨-, p1, p2, -⟩ := H.sizes
  vc_start
  vc_call part_spec O H
  vc_call j_lenp.spec O _ (by omega)
  have l1 : 64 + l ≤ 17124 := by rw [h_j_lenp, h_r_part]; omega
  have := Nat.mul_le_mul l1 (show j - 1 ≤ 2 by omega)
  vc
  rw [h_j_lenp, h_r_part]; rfl
theorem lockat_spec {lk g : Nat} (h1 : lk < 64) (h2 : g ≤ 8) : r_lockat.Does O [lk, g] [hd] fun r _ => r = s.encRespAt lk g := by
  have sz := H.size
  have bh := H.bnd
  obtain ⟨-, -, n2, -, n4, n5, -⟩ := H.nums
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.ok
  have p := H.sizes.2.2.2.2.1 _ a5
  vc_start
  vc_call partat_spec O H (j := rd hd 5) (by omega)
  vc_for y = s.encRespAt lk u ∧ y ≤ 51308 + 5440 * u
  · rw [h_r_partat, n5]; exact ⟨rfl, p⟩
  · vc
    have m : lk / 2 ^ u % 2 ^ 1 = lk / 2 ^ u % 2 := rfl
    have m2 : lk / 2 ^ u % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [m] at hy
    refine ⟨?_, hy ▸ rb_step inv.2 m2⟩
    rw [hy, inv.1, Sheet.encRespAt, Sheet.encRespAt, sum_range_succ, Nat.testBit_eq_decide_div_mod_eq]
    split <;> simp only [decide_eq_true_eq] at * <;> omega
  · vc
    exact inv.1
theorem len_spec : r_size.Does O [k] [hd] fun r _ => r = s.len k := by
  have sz := H.size
  have bh := H.bnd
  obtain ⟨-, -, n2, -, n4, n5, -⟩ := H.nums
  obtain ⟨a1, a2, a3, a4, a5⟩ := H.ok
  vc_start; vc; vc_split
  all_goals (try vc_split)
  all_goals vc
  all_goals unfold Sheet.len; split <;> (try split) <;> omega
theorem slot_spec (hu : u < s.S.length) (hi : i < s.S.length) (ne : u ≠ i) :
    r_slot.Does O [i, u] [] fun r _ => r = s.slot (s.at i) (s.at u) ∧ r < s.S.length - 1 := by
  have a := H.ok
  have e := H.slot hu hi ne
  have b : bit (i < u) = if i < u then 1 else 0 := rfl
  vc_start; vc
  all_goals split at e <;> simp only [*, if_true, if_false] at * <;> omega
end
end Threshold.RPf
