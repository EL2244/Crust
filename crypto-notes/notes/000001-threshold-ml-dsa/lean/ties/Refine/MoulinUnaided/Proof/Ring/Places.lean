import Rust.Std.Spec
/-! # Reading and writing one place of an array, a slice or a vector -/
namespace Refine.MoulinUnaided.Ring.At
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust
variable {α : Type} [Inhabited α]

theorem get_set (l : List α) (i j : ℕ) (x : α) : (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  by_cases h : i = j ∧ i < l.length
  · obtain ⟨rfl, h⟩ := h
    rw [if_pos ⟨rfl, h⟩, getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · rw [if_neg h]
    by_cases e : i = j
    · subst e; rw [List.set_eq_of_length_le (by omega)]
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e]
theorem arr {N : Usize} (a : Array α N) {i : Usize} (hi : i.val < N.val) : a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using hi)) fun x h => by rw [h, getElem!_pos a.val _ (by simpa using hi)]
omit [Inhabited α] in
theorem arr_set {N : Usize} (a : Array α N) {i : Usize} (hi : i.val < N.val) (x : α) :
    a.update i x ⦃ b => b.val = a.val.set i.val x ⦄ :=
  spec_mono (Array.update_spec a i x (by simpa using hi)) fun b h => by simp [h]
theorem arr_cell {N : Usize} (a : Array α N) {i : Usize} (hi : i.val < N.val) :
    a.index_mut_usize i ⦃ r => r.1 = a.val[i.val]! ∧ ∀ x, (r.2 x).val = a.val.set i.val x ⦄ := by
  refine spec_mono (Array.index_mut_usize_spec a i (by simpa using hi)) ?_
  rintro ⟨x, back⟩ ⟨h1, h2⟩
  exact ⟨by rw [getElem!_pos a.val _ (by simpa using hi)]; exact h1, fun y => by dsimp only at h2 ⊢; rw [h2]; simp⟩
theorem vec (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v i hi) fun x h => by rw [h, getElem!_pos v.val _ hi]
theorem vec_cell (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ r =>
      r.1 = v.val[i.val]! ∧ ∀ x, (r.2 x).val = v.val.set i.val x ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v i hi) ?_
  rintro ⟨x, back⟩ ⟨h1, h2⟩
  exact ⟨by rw [getElem!_pos v.val _ hi]; exact h1, fun y => by dsimp only at h2 ⊢; rw [h2]; simp⟩
theorem slice (s : Slice α) {i : Usize} (hi : i.val < s.val.length) : s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec s i hi) fun x h => by rw [h, getElem!_pos s.val _ hi]
omit [Inhabited α] in
theorem slice_set (s : Slice α) {i : Usize} (hi : i.val < s.val.length) (x : α) :
    s.update i x ⦃ t => t.val = s.val.set i.val x ⦄ :=
  spec_mono (Slice.update_spec s i x hi) fun t h => by simp [h]
/-- The places from a up to b. -/
theorem part (s : Slice α) {a b : Usize} (hab : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ t => t.val.length = b.val - a.val ∧
      (∀ i, a.val + i < b.val → t.val[i]! = s.val[a.val + i]!) ∧ t.val = (s.val.drop a.val).take (b.val - a.val) ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨a, b⟩ s (by scalar_tac) hb) fun t h => ?_
  have e : t.val = (s.val.drop a.val).take (b.val - a.val) := h.1
  refine ⟨h.2, fun i hi => ?_, e⟩
  rw [e, getElem!_pos _ i (by simp; omega), getElem!_pos s.val _ (by omega)]; simp
omit [Inhabited α] in
theorem vec_setSlice (v : alloc.vec.Vec α) (i : ℕ) (s : List α) : (v.setSlice! i s).val = v.val.setSlice! i s := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
theorem signed64 {x : U64} (h : x.val < 2 ^ 63) : (UScalar.hcast .I64 x).val = x.val := by
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
end Refine.MoulinUnaided.Ring.At
