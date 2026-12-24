import Refine.MoulinUnaided.Proof.Program.Grow
import Refine.MoulinUnaided.Proof.Program.Maps
import Refine.MoulinUnaided.Proof.Loops
/-! # Reading and writing one cell of a vector or a slice -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
variable {α : Type} [Inhabited α]

theorem get_set (l : List α) (i j : ℕ) (x : α) : (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  by_cases h : i = j ∧ i < l.length
  · obtain ⟨rfl, h⟩ := h
    rw [if_pos ⟨rfl, h⟩, getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · rw [if_neg h]
    by_cases e : i = j
    · subst e; rw [List.set_eq_of_length_le (by omega)]
    · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne e]
theorem vec_read (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact spec_mono (alloc.vec.Vec.index_usize_spec v i hi) fun x h => by rw [h, getElem!_pos v.val _ hi]
theorem slice_read (s : Slice α) {i : Usize} (hi : i.val < s.val.length) : s.index_usize i ⦃ x => x = s.val[i.val]! ⦄ :=
  spec_mono (Slice.index_usize_spec s i hi) fun x h => by rw [h, getElem!_pos s.val _ hi]
omit [Inhabited α] in
theorem slice_set (s : Slice α) {i : Usize} (hi : i.val < s.val.length) (x : α) :
    s.update i x ⦃ t => t.val = s.val.set i.val x ⦄ :=
  spec_mono (Slice.update_spec s i x hi) fun t h => by simp [h]
theorem vec_cell (v : alloc.vec.Vec α) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i ⦃ r =>
      r.1 = v.val[i.val]! ∧ ∀ x, (r.2 x).val = v.val.set i.val x ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  refine spec_mono (alloc.vec.Vec.index_mut_usize_spec v i hi) ?_
  rintro ⟨x, back⟩ ⟨h1, h2⟩
  exact ⟨by rw [getElem!_pos v.val _ hi]; exact h1, fun y => by dsimp only at h2 ⊢; rw [h2]; simp⟩
theorem slice_get {l : List α} {a b i : ℕ} (hb : b ≤ l.length) (hi : a + i < b) : (List.slice a b l)[i]! = l[a + i]! := by
  rw [getElem!_pos _ _ (by simp [List.slice]; omega), getElem!_pos l _ (by omega)]
  simp [List.slice]

omit [Inhabited α] in
theorem vec_setSlice (v : alloc.vec.Vec α) (i : ℕ) (s : List α) : (v.setSlice! i s).val = v.val.setSlice! i s := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]

/-- l' is l with the values v written at the len places from out on. -/
def Wrote (l l' : List U64) (out len : ℕ) (v : ℕ → Fp) : Prop := l'.length = l.length ∧
  (∀ w, ¬ (out ≤ w ∧ w < out + len) → l'[w]! = l[w]!) ∧ ∀ i < len, Word l'[out + i]! (v i)
theorem Wrote.setSlice {l s : List U64} {out len v} (room : out + len ≤ l.length) (h : Fps s len v) :
    Wrote l (l.setSlice! out s) out len v := by
  refine ⟨by simp, fun w hw => ?_, fun i hi => ?_⟩
  · by_cases e : w < out
    · exact List.getElem!_setSlice!_prefix _ _ _ _ e
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by rw [h.1]; omega)
  · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by rw [h.1]; omega, by omega⟩, Nat.add_sub_cancel_left]
    exact h.2 i hi
theorem Fps.set {l n x} (h : Fps l n x) {i : ℕ} (hi : i < n) {a y} (ha : Word a y) :
    Fps (l.set i a) n (Function.update x i y) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [get_set]
  by_cases e : i = j
  · subst e; rw [if_pos ⟨rfl, h.1 ▸ hi⟩, Function.update_self]; exact ha
  · rw [if_neg fun c => e c.1, Function.update_of_ne (Ne.symm e)]; exact h.2 j hj
theorem Fps.congr {l n x y} (h : Fps l n x) (e : ∀ i < n, x i = y i) : Fps l n y := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem word_zero {a : U64} (h : a.val = 0) : Word a (0 : Fp) := by rw [Word, h, ZMod.val_zero]
end Refine.MoulinUnaided.Prog
