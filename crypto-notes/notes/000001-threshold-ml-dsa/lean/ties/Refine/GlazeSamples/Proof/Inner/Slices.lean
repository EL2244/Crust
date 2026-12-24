import Refine.GlazeSamples.Proof.Inner.Base
/-! # Parts of slices, place by place -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Outer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own
variable {T : Type} [Inhabited T]

/-- r is the part of s from a to b, and back puts a list of that length in its place. -/
def Cut (s r : List T) (a b : ℕ) : Prop := r.length = b - a ∧ ∀ i < b - a, r[i]! = s[a + i]!
def Put (s x y : List T) (a b : ℕ) : Prop := y.length = s.length ∧ ∀ j, y[j]! = if a ≤ j ∧ j < b then x[j - a]! else s[j]!

theorem cut_slice (s : List T) {a b : ℕ} (h : b ≤ s.length) : Cut s (s.slice a b) a b :=
  ⟨by rw [List.slice_length]; omega, fun i hi => by rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]⟩
theorem cut_drop (s : List T) (a : ℕ) : Cut s (s.drop a) a s.length := ⟨by simp, fun i _ => by simp [List.getElem!_eq_getElem?_getD]⟩
theorem put_set (s x : List T) {a b : ℕ} (hab : a ≤ b) (h : b ≤ s.length) (hx : x.length = b - a) : Put s x (s.setSlice! a x) a b := by
  refine ⟨by simp, fun j => ?_⟩
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]
  · by_cases c : j < a
    · rw [List.getElem!_setSlice!_prefix _ _ _ _ c]
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
theorem range_mut (s : Slice T) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r back => Cut s.val r.val a.val b.val ∧
      ∀ x : Slice T, x.val.length = b.val - a.val → Put s.val x.val (back x).val a.val b.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s hab h) ?_
  rintro ⟨r, back⟩ ⟨e0, -, e'⟩
  exact ⟨by rw [show r.val = _ from e0]; exact cut_slice _ h, fun x hx => by rw [e', Slice.setSlice!_val]; exact put_set _ _ hab h hx⟩
theorem from_mut (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ r back => Cut s.val r.val a.val s.val.length ∧
      ∀ x : Slice T, x.val.length = s.val.length - a.val → Put s.val x.val (back x).val a.val s.val.length ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ s h) ?_
  rintro ⟨r, back⟩ ⟨e0, -, e'⟩
  exact ⟨by rw [show r.val = _ from e0]; exact cut_drop _ _, fun x hx => by rw [e']; exact put_set _ _ h le_rfl hx⟩
theorem vec_range_mut (s : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val ≤ s.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r back => Cut s.val r.val a.val b.val ∧
      ∀ x : Slice T, x.val.length = b.val - a.val → Put s.val x.val (back x).val a.val b.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  exact spec_bind (range_mut s.slice a b hab h) fun ⟨r, back⟩ e => (spec_ok _).2 e
theorem vec_from_mut (s : alloc.vec.Vec T) (a : Usize) (h : a.val ≤ s.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) s ⟨a⟩ ⦃ r back => Cut s.val r.val a.val s.val.length ∧
      ∀ x : Slice T, x.val.length = s.val.length - a.val → Put s.val x.val (back x).val a.val s.val.length ⦄ := by
  unfold alloc.vec.Vec.index_mut
  exact spec_bind (from_mut s.slice a h) fun ⟨r, back⟩ e => (spec_ok _).2 e
theorem range_at (s : Slice T) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r => Cut s.val r.val a.val b.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s hab h) ?_
  rintro r ⟨e0, -⟩
  rw [show r.val = _ from e0]; exact cut_slice _ h
theorem vec_range_at (s : alloc.vec.Vec T) (a b : Usize) (hab : a.val ≤ b.val) (h : b.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) s ⟨a, b⟩ ⦃ r => Cut s.val r.val a.val b.val ⦄ := range_at s.slice a b hab h
theorem get_set (l : List T) (i j : ℕ) (a : T) : (l.set i a)[j]! = if j = i ∧ i < l.length then a else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> simp_all
theorem get_push (l : List T) (a : T) (j : ℕ) : (l ++ [a])[j]! = if j < l.length then l[j]! else if j = l.length then a else default := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  split_ifs with c d
  · rfl
  · simp [d]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem at_spec (s : Slice T) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i ⦃ r => r = s.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec s i h) fun r e => by rw [e, getElem!_pos s.val i.val h]
theorem array_at {n : Usize} (s : Std.Array T n) (i : Usize) (h : i.val < n.val) : Array.index_usize s i ⦃ r => r = s.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec s i (by simpa using h)) fun r e => by rw [e, getElem!_pos s.val i.val (by simpa using h)]
theorem vec_at (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s i ⦃ r => r = s.val[i.val]! ⦄ := at_spec s.slice i h
instance somePart : Inhabited inner.Part := ⟨⟨0#usize, 0#usize⟩⟩
instance somePiece : Inhabited inner.Piece := ⟨⟨0#usize, 0#usize, 0#usize⟩⟩
abbrev Long : Prop := Usize.max = 2 ^ 64 - 1
omit [Inhabited T] in
theorem deref_val (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem group_val : inner.GROUP.val = 13 := by unfold inner.GROUP; rfl

end Refine.GlazeSamples.Inner.Outer
