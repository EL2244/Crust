import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import Rust.MoulinMajorityFull.Funs.PackedSums
import Rust.Std.DefaultsSpec
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

theorem sums_has_loop_spec (list : Slice U8) (seat : U8) (it : core.ops.range.Range Usize) (found : Bool)
    (h1 : it.start.val ≤ list.val.length) (h2 : it.end.val = list.val.length)
    (h3 : found = decide (seat ∈ list.val.take it.start.val)) :
    packed.sums.has_loop it list seat found ⦃ b => b = decide (seat ∈ list.val) ⦄ := by
  unfold packed.sums.has_loop
  refine loop.spec_decr_nat (fun x => list.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ list.val.length ∧ x.1.end.val = list.val.length ∧
      x.2 = decide (seat ∈ list.val.take x.1.start.val)) _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨r, f⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.has_loop.body
  dsimp only at *
  by_cases hlt : r.start.val < r.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec r hlt as ⟨o, r', ho, hs, he⟩
    subst ho
    simp only []
    step as ⟨v, hv⟩
    have ht : list.val.take (r.start.val + 1) = list.val.take r.start.val ++ [list.val[r.start.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    split
    · rename_i e
      simp only [spec_ok]
      refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
      rw [hs, ht]; simp [← hv, e]
    · rename_i e
      simp only [spec_ok]
      refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
      rw [hs, ht, a3]; simp [← hv]
      intro h; exact absurd h.symm e
  · step with core.iter.range.IteratorRange.next_Usize_none_spec r (by omega) as ⟨o, r', ho, hr⟩
    subst ho
    simp only [spec_ok]
    rw [a3, show r.start.val = list.val.length by omega, List.take_length]

@[step] theorem sums_has_spec (list : Slice U8) (seat : U8) :
    packed.sums.has list seat ⦃ b => b = decide (seat ∈ list.val) ⦄ := by
  unfold packed.sums.has
  exact sums_has_loop_spec list seat _ false (by simp) (by simp) (by simp)

theorem sums_place_loop_spec (list : Slice U8) (hl : list.val.Nodup) (seat : U8) (it : core.ops.range.Range Usize)
    (at0 : Usize) (h1 : it.start.val ≤ list.val.length) (h2 : it.end.val = list.val.length)
    (h3 : at0.val = if seat ∈ list.val.take it.start.val then list.val.idxOf seat else list.val.length) :
    packed.sums.place_loop it list seat at0 ⦃ r => r.val = if seat ∈ list.val then list.val.idxOf seat else list.val.length ⦄ := by
  unfold packed.sums.place_loop
  refine loop.spec_decr_nat (fun x => list.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ list.val.length ∧ x.1.end.val = list.val.length ∧
      x.2.val = if seat ∈ list.val.take x.1.start.val then list.val.idxOf seat else list.val.length) _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨r, a⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.place_loop.body
  dsimp only at *
  by_cases hlt : r.start.val < r.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec r hlt as ⟨o, r', ho, hs, he⟩
    subst ho
    simp only []
    step as ⟨v, hv⟩
    have hlt' : r.start.val < list.val.length := by omega
    have ht : list.val.take (r.start.val + 1) = list.val.take r.start.val ++ [list.val[r.start.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt']; rfl
    split
    · rename_i e
      simp only [spec_ok]
      refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
      have hs' : seat = list.val[r.start.val] := by rw [← e, hv]
      have hm : seat ∈ list.val.take (r.start.val + 1) := by
        rw [ht, List.mem_append, List.mem_singleton]; exact Or.inr hs'
      have hi := List.get_idxOf hl ⟨r.start.val, hlt'⟩
      rw [List.get_eq_getElem] at hi
      rw [hs, if_pos hm, hs', hi]
    · rename_i e
      simp only [spec_ok]
      refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
      have hne : seat ≠ list.val[r.start.val] := fun h => e (by rw [hv, h])
      have hm : seat ∈ list.val.take (r.start.val + 1) ↔ seat ∈ list.val.take r.start.val := by
        rw [ht, List.mem_append, List.mem_singleton]; exact or_iff_left hne
      rw [hs, a3]; simp only [hm]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec r (by omega) as ⟨o, r', ho, hr⟩
    subst ho
    simp only [spec_ok]
    rw [a3, show r.start.val = list.val.length by omega, List.take_length]

@[step] theorem sums_place_spec (list : Slice U8) (hl : list.val.Nodup) (seat : U8) :
    packed.sums.place list seat ⦃ r => r.val = if seat ∈ list.val then list.val.idxOf seat else list.val.length ⦄ := by
  unfold packed.sums.place
  exact sums_place_loop_spec list hl seat _ _ (by simp) (by simp) (by simp)

@[step] theorem sums_open_count_spec (seats : Slice U8) (degree : Usize) (hd : degree.val + 1 ≤ Usize.max) :
    packed.sums.open_count seats degree ⦃ r => r.val = seats.val.length - degree.val - 1 ⦄ := by
  unfold packed.sums.open_count
  step as ⟨i1, hi1⟩
  split
  · rename_i hg
    have : seats.val.length > degree.val + 1 := by simp [Slice.len] at hg; scalar_tac
    step*
  · rename_i hg
    have : seats.val.length ≤ degree.val + 1 := by simp [Slice.len] at hg; scalar_tac
    simp only [spec_ok]; scalar_tac

theorem take_rotate_succ {α : Type} (l : List α) (g j : ℕ) (hj : j < l.length) :
    (l.rotate g).take (j + 1) = (l.rotate g).take j ++ [l[(g + j) % l.length]'(Nat.mod_lt _ (by omega))] := by
  have hj' : j < (l.rotate g).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hj', List.getElem_rotate, Nat.add_comm j g]
  rfl

theorem sums_opened_loop_spec (seats : Slice U8) (g : Usize) (it : core.ops.range.Range Usize) (out : alloc.vec.Vec U8)
    (h1 : it.start.val ≤ it.end.val) (h2 : it.end.val ≤ seats.val.length) (hg : g.val + seats.val.length ≤ Usize.max)
    (h3 : out.val = (seats.val.rotate g.val).take it.start.val) :
    packed.sums.opened_loop it seats g out ⦃ r => r.val = (seats.val.rotate g.val).take it.end.val ⦄ := by
  unfold packed.sums.opened_loop
  refine loop.spec_decr_nat (fun x => it.end.val - x.1.start.val)
    (fun x => x.1.start.val ≤ it.end.val ∧ x.1.end = it.end ∧
      x.2.val = (seats.val.rotate g.val).take x.1.start.val) _ _ _ ?_ ⟨h1, rfl, h3⟩
  rintro ⟨r, o⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.opened_loop.body
  dsimp only at *
  by_cases hlt : r.start.val < r.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec r hlt as ⟨x, r', hx, hs, he⟩
    subst hx
    simp only []
    have hlen : r.start.val < seats.val.length := by rw [a2] at hlt; omega
    step as ⟨i, hi⟩
    step as ⟨i2, hi2⟩
    have hi2' : i2.val < seats.val.length := by rw [hi2]; simp [Slice.len]; exact Nat.mod_lt _ (by omega)
    step as ⟨v, hv⟩
    step as ⟨o', ho'⟩
    refine ⟨by rw [a2] at hlt; omega, by rw [he, a2], ?_, by rw [a2] at hlt; omega⟩
    rw [ho', hs, a3, take_rotate_succ _ _ _ hlen]
    congr 2
    rw [hv]; congr 1; rw [hi2, hi]; simp [Slice.len]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec r (by omega) as ⟨x, r', hx, hr⟩
    subst hx
    simp only [spec_ok]
    rw [a3, show r.start.val = it.end.val by rw [a2] at hlt; omega]

@[step] theorem sums_opened_spec (seats : Slice U8) (degree g : Usize) (hd : degree.val + 1 ≤ Usize.max)
    (hg : g.val + seats.val.length ≤ Usize.max) :
    packed.sums.opened seats degree g ⦃ r => r.val = (seats.val.rotate g.val).take (seats.val.length - degree.val - 1) ⦄ := by
  unfold packed.sums.opened
  step with sums_open_count_spec seats degree hd as ⟨c, hc⟩
  refine spec_mono (sums_opened_loop_spec seats g _ _ (by simp) (by simp; omega) hg (by simp [alloc.vec.Vec.with_capacity])) ?_
  intro r hr; rw [hr, hc]

theorem sums_told_loop0_spec (dealer : U8) (O : alloc.vec.Vec U8) (it : core.ops.range.Range Usize) (out : alloc.vec.Vec U8)
    (h1 : it.start.val ≤ O.val.length) (h2 : it.end.val = O.val.length)
    (h3 : out.val = (O.val.take it.start.val).filter (· ≠ dealer)) :
    packed.sums.told_loop0 it dealer O out ⦃ r => r.val = O.val.filter (· ≠ dealer) ⦄ := by
  unfold packed.sums.told_loop0
  refine loop.spec_decr_nat (fun x => O.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ O.val.length ∧ x.1.end.val = O.val.length ∧
      x.2.val = (O.val.take x.1.start.val).filter (· ≠ dealer)) _ _ _ ?_ ⟨h1, h2, h3⟩
  rintro ⟨r, o⟩ ⟨a1, a2, a3⟩
  unfold packed.sums.told_loop0.body
  dsimp only at *
  by_cases hlt : r.start.val < r.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec r hlt as ⟨x, r', hx, hs, he⟩
    subst hx
    simp only []
    have hl : r.start.val < O.val.length := by omega
    have ht : O.val.take (r.start.val + 1) = O.val.take r.start.val ++ [O.val[r.start.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hl]; rfl
    step as ⟨v, hv⟩
    split
    · rename_i e
      have this : O.val[r.start.val] ≠ dealer := by rw [← hv]; intro h; simp [h] at e
      step as ⟨v', hv'⟩
      step as ⟨o', ho'⟩
      · have e1 := congrArg List.length a3
        have e2 := List.length_filter_le (fun x : U8 => decide (x ≠ dealer)) (O.val.take r.start.val)
        have e3 := O.property
        simp only [List.length_take] at e1 e2
        scalar_tac
      refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
      rw [ho', hs, a3, ht, List.filter_append, hv']
      simp only [List.filter_cons, List.filter_nil]
      rw [if_pos (decide_eq_true this)]
    · rename_i e
      have this : O.val[r.start.val] = dealer := by rw [← hv]; by_contra h; exact e (by simp [bne_iff_ne, h])
      simp only [spec_ok]
      refine ⟨by omega, by rw [he]; omega, ?_, by omega⟩
      rw [hs, a3, ht, List.filter_append]
      simp only [List.filter_cons, List.filter_nil]
      rw [if_neg (by rw [this]; simp), List.append_nil]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec r (by omega) as ⟨x, r', hx, hr⟩
    subst hx
    simp only [spec_ok]
    rw [a3, show r.start.val = O.val.length by omega, List.take_length]

theorem sums_told_loop1_spec (O : alloc.vec.Vec U8) (it : core.ops.range.Range Usize) (out : alloc.vec.Vec U8)
    (h0 : 1 ≤ it.start.val) (h1 : it.start.val ≤ O.val.length ∨ O.val.length ≤ 1) (h2 : it.end.val = O.val.length)
    (h3 : out.val = (O.val.take it.start.val).drop 1) :
    packed.sums.told_loop1 it O out ⦃ r => r.val = O.val.drop 1 ⦄ := by
  unfold packed.sums.told_loop1
  refine loop.spec_decr_nat (fun x => O.val.length - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ (x.1.start.val ≤ O.val.length ∨ O.val.length ≤ 1) ∧ x.1.end.val = O.val.length ∧
      x.2.val = (O.val.take x.1.start.val).drop 1) _ _ _ ?_ ⟨h0, h1, h2, h3⟩
  rintro ⟨r, o⟩ ⟨a0, a1, a2, a3⟩
  unfold packed.sums.told_loop1.body
  dsimp only at *
  by_cases hlt : r.start.val < r.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec r hlt as ⟨x, r', hx, hs, he⟩
    subst hx
    simp only []
    have hl : r.start.val < O.val.length := by omega
    have ht : O.val.take (r.start.val + 1) = O.val.take r.start.val ++ [O.val[r.start.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hl]; rfl
    step as ⟨v, hv⟩
    step as ⟨o', ho'⟩
    · have e1 := congrArg List.length a3
      have e3 := O.property
      simp only [List.length_take, List.length_drop] at e1
      scalar_tac
    refine ⟨by omega, by omega, by rw [he]; omega, ?_, by omega⟩
    rw [ho', hs, a3, ht, List.drop_append_of_le_length (by simp; omega), hv]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec r (by omega) as ⟨x, r', hx, hr⟩
    subst hx
    simp only [spec_ok]
    rw [a3]
    rcases a1 with a1 | a1
    · rw [show r.start.val = O.val.length by omega, List.take_length]
    · rw [List.drop_eq_nil_of_le (by simp; omega), List.drop_eq_nil_of_le (by omega)]

def toldB (seats : List U8) (degree g : ℕ) (d : U8) : List U8 :=
  let O := (seats.rotate g).take (seats.length - degree - 1)
  if d ∈ seats then (if d ∈ O then O.filter (· ≠ d) else O.drop 1) else O

@[step] theorem sums_told_spec (seats : Slice U8) (degree : Usize) (dealer : U8) (g : Usize) (hd : degree.val + 1 ≤ Usize.max)
    (hg : g.val + seats.val.length ≤ Usize.max) :
    packed.sums.told seats degree dealer g ⦃ r => r.val = toldB seats.val degree.val g.val dealer ⦄ := by
  unfold packed.sums.told toldB
  step with sums_opened_spec seats degree g hd hg as ⟨O, hO⟩
  step with sums_has_spec seats dealer as ⟨b, hb⟩
  subst hb
  by_cases hm : dealer ∈ seats.val
  · simp only [hm, decide_true, if_true]
    step with sums_has_spec (alloc.vec.Vec.deref O) dealer as ⟨b1, hb1⟩
    subst hb1
    by_cases hm1 : dealer ∈ O.val
    · have hm1' : dealer ∈ (alloc.vec.Vec.deref O).val := by simpa [alloc.vec.Vec.deref] using hm1
      simp only [hm1', decide_true, if_true, ← hO, hm1]
      exact sums_told_loop0_spec dealer O _ _ (by simp) (by simp) (by simp [alloc.vec.Vec.with_capacity])
    · have hm1' : dealer ∉ (alloc.vec.Vec.deref O).val := by simpa [alloc.vec.Vec.deref] using hm1
      simp only [hm1', decide_false, Bool.false_eq_true, if_false, ← hO, hm1]
      refine sums_told_loop1_spec O _ _ (by simp) ?_ (by simp) ?_
      · simp; omega
      · simp [alloc.vec.Vec.with_capacity]
  · simp only [hm, decide_false, Bool.false_eq_true, if_false, spec_ok]
    rw [hO]

theorem map_val_injective : Function.Injective (fun x : U8 => x.val) := fun _ _ h => UScalar.eq_of_val_eq h

theorem val_mem {l : List U8} {d : U8} : d.val ∈ l.map (·.val) ↔ d ∈ l := by
  constructor
  · intro h; obtain ⟨x, hx, e⟩ := List.mem_map.1 h
    exact (map_val_injective e) ▸ hx
  · intro h; exact List.mem_map_of_mem h

theorem toldB_val (seats : List U8) (hs : seats.Nodup) (degree g : ℕ) (d : U8) :
    (toldB seats degree g d).map (·.val) = toldN (seats.map (·.val)) degree d.val g := by
  have hO : (((seats.rotate g).take (seats.length - degree - 1)).map (·.val)) = openN (seats.map (·.val)) degree g := by
    simp [openN, List.map_take, List.map_rotate]
  have hn : ((seats.rotate g).take (seats.length - degree - 1)).Nodup :=
    ((List.nodup_rotate).2 hs).sublist (List.take_sublist _ _)
  unfold toldB toldN
  rw [← hO]
  simp only [val_mem]
  split_ifs
  · rw [(hn.map map_val_injective).erase_eq_filter, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    by_cases h : x = d
    · subst h; simp
    · have : x.val ≠ d.val := fun e => h (map_val_injective e)
      simp [h, this]
  · rw [List.map_drop, List.drop_one]
  · rfl
end Refine.MoulinMajorityFull.Packed
