import Rust.Std.Spec
/-! # Ranges of vectors and slices -/
namespace Refine.FrazilRobust.Proof.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
variable {T : Type}

theorem vec_head (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨n⟩ ⦃ s => s.val = v.val.take n.val ⦄ := by
  step as ⟨s, e, _⟩; simp [e, List.slice]
theorem vec_tail (v : alloc.vec.Vec T) (n : Usize) (h : n.val ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨n⟩ ⦃ s => s.val = v.val.drop n.val ⦄ := by
  step as ⟨s, e, _⟩; simp [e]
theorem slice_head (v : Slice T) (n : Usize) (h : n.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨n⟩ ⦃ s => s.val = v.val.take n.val ⦄ := by
  step as ⟨s, e, _⟩; simp [e, List.slice]
theorem slice_tail (v : Slice T) (n : Usize) (h : n.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨n⟩ ⦃ s => s.val = v.val.drop n.val ⦄ := by
  step as ⟨s, e, _⟩; simp [e]
theorem slice_part (v : Slice T) (a b : Usize) (h : a.val ≤ b.val) (h' : b.val ≤ v.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) v ⟨a, b⟩ ⦃ s => s.val = (v.val.drop a.val).take (b.val - a.val) ⦄ := by
  step as ⟨s, e, _⟩; simp [e, List.slice]
theorem array_at {n : Usize} (a : Array T n) (i : Usize) (h : i.val < n.val) : Array.index_usize a i = ok (a.val[i.val]'(by simpa using h)) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Array.index_usize_spec a i (by simpa using h))
  exact e
theorem ok_step {α β : Type} {x : Result α} {k : α → Result β} {Q : β → Prop} {a} (e : x = ok a) (h : k a ⦃ Q ⦄) : (x >>= k) ⦃ Q ⦄ := by
  rw [e, bind_tc_ok]; exact h
theorem ite_spec {β : Type} {c : Prop} [Decidable c] {a b : Result β} {Q : β → Prop} (h : c → a ⦃ Q ⦄) (h' : ¬ c → b ⦃ Q ⦄) : (if c then a else b) ⦃ Q ⦄ := by
  split
  exacts [h ‹_›, h' ‹_›]
/-- An array after a copy from a slice of its length. -/
theorem copy_into {n : Usize} (a : Array U8 n) (s : Slice U8) (h : s.val.length = n.val) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 a.to_slice s ⦃ t => (a.from_slice t).val = s.val ⦄ :=
  spec_mono (core.slice.Slice.copy_from_slice.step_spec _ _ s (by simp [h])) fun t e => by rw [e, Array.from_slice_val _ _ h]

end Refine.FrazilRobust.Proof.Lists
