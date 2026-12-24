import Refine.MoulinMajorityFull.Proof.PointsSpecMixAll
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Rust.MoulinMajorityFull.Funs.PackedCover
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable {K : Type} [_root_.Field K] [DecidableEq K]

def partL (pts : List K) (me D : ℕ) (streams : List K) (x : K) (g : ℕ) : K :=
  weighL ((lagrL pts x).eraseIdx me) (colL (streams.take ((pts.length - 1) * D)) D g)
def ownL (pts : List K) (me k D : ℕ) (streams ties slots : List K) (g : ℕ) : K :=
  ((lagrL pts (slots.getD 0 0)).getD me 0)⁻¹ * (ties.getD (k * g) 0 - partL pts me D streams (slots.getD 0 0) g)
def toldCL (pts : List K) (me k D : ℕ) (streams ties slots : List K) (n : ℕ) : K :=
  let g := n / (k - 1); let s := n % (k - 1) + 1
  partL pts me D streams (slots.getD s 0) g + (lagrL pts (slots.getD s 0)).getD me 0 * ownL pts me k D streams ties slots g -
    ties.getD (k * g + s) 0

variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
theorem cover_loop0_spec (dealers : Slice U8) (hn : (dealers.val.map (·.val)).Nodup) (dealer : U8) :
    packed.cover.cover_loop0 ⟨0#usize, Slice.len dealers⟩ dealers dealer (Slice.len dealers) ⦃ me =>
      me.val = (dealers.val.map (·.val)).idxOf dealer.val ⦄ := by
  unfold packed.cover.cover_loop0
  refine Turns.span_loop _ (fun p (me : Usize) => me.val =
      if dealer.val ∈ (dealers.val.map (·.val)).take p then (dealers.val.map (·.val)).idxOf dealer.val
      else dealers.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' me hi en I0
    have hl : i.val < dealers.val.length := by simpa using hi
    simp only [packed.cover.cover_loop0.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have htake : (dealers.val.map (·.val)).take (i.val + 1) = (dealers.val.map (·.val)).take i.val ++ [x.val] := by
      rw [List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem hl, hx]; rfl
    split
    · rename_i e
      refine ⟨_, rfl, ?_⟩
      have e' : (dealers.val.map (·.val))[i.val]'(by simpa using hl) = dealer.val := by simp [← hx, e]
      rw [htake, if_pos (by simp [← e', hx])]
      rw [← e', List.Nodup.idxOf_getElem hn]
    · rename_i e
      refine ⟨_, rfl, ?_⟩
      have e' : x.val ≠ dealer.val := fun h => e (UScalar.eq_of_val_eq h)
      rw [htake, I0]
      simp only [List.mem_append, List.mem_singleton]
      by_cases hm : dealer.val ∈ (dealers.val.map (·.val)).take i.val
      · simp [hm]
      · simp [hm, Ne.symm e']
  · intro it it' me en I0
    simp only [packed.cover.cover_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have e : (dealers.val.map (·.val)).take (Slice.len dealers).val = dealers.val.map (·.val) :=
      List.take_of_length_le (by simp)
    rw [I0, e]
    split
    · rfl
    · rename_i h; rw [List.idxOf_eq_length h]; simp

omit [X : Rust.Ext] in
theorem eraseIdx_take_succ {α : Type} (l : List α) {i : ℕ} (hi : i < l.length) (me : ℕ) :
    (l.take (i + 1)).eraseIdx me = if i = me then (l.take i).eraseIdx me else (l.take i).eraseIdx me ++ [l[i]] := by
  have hl : (l.take i).length = i := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  split
  · rename_i e; subst e
    rw [List.eraseIdx_append_of_length_le (by omega), hl, Nat.sub_self, List.eraseIdx_cons_zero, List.append_nil,
      List.eraseIdx_of_length_le (by omega)]
  · rename_i e
    rcases Nat.lt_or_gt_of_ne e with h | h
    · rw [List.eraseIdx_append_of_length_le (by omega), hl, List.eraseIdx_of_length_le (l := l.take i) (by omega)]
      rw [List.eraseIdx_of_length_le (by simp; omega)]
    · rw [List.eraseIdx_append_of_lt_length (by omega)]

omit [X : Rust.Ext] in
theorem cover_row_spec (me m : Usize) (all row : alloc.vec.Vec F) (hm : m.val ≤ all.val.length)
    (hr : row.val.length + m.val ≤ Usize.max) :
    packed.cover.cover_loop1_loop0 ⟨0#usize, m⟩ me all row ⦃ r =>
      r.val = row.val ++ (all.val.take m.val).eraseIdx me.val ⦄ := by
  unfold packed.cover.cover_loop1_loop0
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec F) => r.val = row.val ++ (all.val.take p).eraseIdx me.val) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' r hi en I0
    have hl : i.val < all.val.length := by omega
    by_cases e : i = me
    · subst e
      simp [packed.cover.cover_loop1_loop0.body, en, I0, eraseIdx_take_succ _ hl]
    · have e' : i.val ≠ me.val := fun h => e (UScalar.eq_of_val_eq h)
      have eb : (i != me) = true := by simpa using e
      simp [packed.cover.cover_loop1_loop0.body, en]
      rw [if_neg e']
      step as ⟨x, hx⟩
      have hlen : r.val.length < Usize.max := by
        have := List.length_eraseIdx_le (all.val.take i.val) me.val
        rw [I0, List.length_append]; simp at this; omega
      step as ⟨r', hr'⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr', I0, eraseIdx_take_succ _ hl, if_neg e', hx]; simp
  · intro it it' r en I0
    simp only [packed.cover.cover_loop1_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0⟩

omit [X : Rust.Ext] in
theorem cover_weights_spec (L : Laws I m) (slots : Slice F) (hl : Goods L slots.val) (n me : Usize) (hme : me.val < n.val)
    (pts : alloc.vec.Vec F) (hp : Goods L pts.val) (hn : pts.val.length = n.val)
    (weights : alloc.vec.Vec (alloc.vec.Vec F)) (mine : alloc.vec.Vec F) (hw : weights.val = []) (hm : mine.val = []) :
    packed.cover.cover_loop1 I ⟨0#usize, Slice.len slots⟩ slots n me pts weights mine ⦃ r =>
      (∀ w ∈ r.1.val, Goods L w.val) ∧
      r.1.val.map (fun w => w.val.map L.val) = (List.range slots.val.length).map (fun s =>
        (lagrL (pts.val.map L.val) ((slots.val.map L.val).getD s 0)).eraseIdx me.val) ∧
      Goods L r.2.val ∧ r.2.val.map L.val = (List.range slots.val.length).map (fun s =>
        (lagrL (pts.val.map L.val) ((slots.val.map L.val).getD s 0)).getD me.val 0) ⦄ := by
  unfold packed.cover.cover_loop1
  refine Turns.span_loop _ (fun p (x : alloc.vec.Vec (alloc.vec.Vec F) × alloc.vec.Vec F) =>
    x.1.val.length = p ∧ (∀ w ∈ x.1.val, Goods L w.val) ∧
      x.1.val.map (fun w => w.val.map L.val) = (List.range p).map (fun s =>
        (lagrL (pts.val.map L.val) ((slots.val.map L.val).getD s 0)).eraseIdx me.val) ∧
      Goods L x.2.val ∧ x.2.val.map L.val = (List.range p).map (fun s =>
        (lagrL (pts.val.map L.val) ((slots.val.map L.val).getD s 0)).getD me.val 0)) _ _ _ _ (by simp)
    ⟨by simp [hw], by simp [hw], by simp [hw], by simp [Goods, hm], by simp [hm]⟩ ?_ ?_
  · rintro i it it' ⟨W, M⟩ hi en ⟨I1, I2, I3, I4, I5⟩
    have hs : i.val < slots.val.length := by simpa using hi
    simp only [packed.cover.cover_loop1.body, en, bind_tc_ok]
    step as ⟨x, hx⟩
    have hgx : L.good x := hl x (by rw [hx]; exact List.getElem_mem hs)
    step with points_lagrange_spec L (alloc.vec.Vec.deref pts) (by simpa [alloc.vec.Vec.deref] using hp) x hgx as ⟨all, hg, hall⟩
    have hall' : all.val.map L.val = lagrL (pts.val.map L.val) (L.val x) := by
      simpa [alloc.vec.Vec.deref, Slice.from_val] using hall
    have hlen : all.val.length = n.val := by
      have := congrArg List.length hall'; simp [lagrL_length] at this; omega
    step as ⟨i1, hi1⟩
    step with cover_row_spec me n all (alloc.vec.Vec.with_capacity F i1) (by omega)
      (by simp [alloc.vec.Vec.with_capacity]; scalar_tac) as ⟨row, hrow⟩
    have hW : W.val.length < Usize.max := by rw [I1]; scalar_tac
    step as ⟨W', hW'⟩
    step as ⟨y, hy⟩
    have hM : M.val.length < Usize.max := by have := congrArg List.length I5; simp at this; rw [this]; scalar_tac
    step as ⟨M', hM'⟩
    have hval : (slots.val.map L.val).getD i.val 0 = L.val x := by simp [hx, List.getD_eq_getElem?_getD, hs]
    have hrow' : row.val = all.val.eraseIdx me.val := by
      rw [hrow]; simp [alloc.vec.Vec.with_capacity, List.take_of_length_le (by omega : all.val.length ≤ n.val)]
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hW']; simp [I1]
    · intro w hw'
      rw [hW', List.mem_append] at hw'
      rcases hw' with hw' | hw'
      · exact I2 w hw'
      · simp at hw'; subst hw'; rw [hrow']; exact fun z hz => hg z (List.mem_of_mem_eraseIdx hz)
    · rw [hW', List.map_append, I3, List.range_succ, List.map_append]
      simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [hval, ← hall', hrow', List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.map_append,
        List.map_take, List.map_drop]
    · intro z hz
      rw [hM', List.mem_append] at hz
      rcases hz with hz | hz
      · exact I4 z hz
      · simp at hz; rw [hz, hy]; exact hg _ (List.getElem_mem _)
    · rw [hM', List.map_append, I5, List.range_succ, List.map_append]
      have hme' : me.val < all.val.length := by omega
      simp only [List.map_cons, List.map_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [hval, ← hall', hy, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  · rintro it it' ⟨W, M⟩ en ⟨I1, I2, I3, I4, I5⟩
    simp only [packed.cover.cover_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I2, by simpa using I3, I4, by simpa using I5⟩
end Refine.MoulinMajorityFull.Packed
