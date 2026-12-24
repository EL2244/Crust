import Refine.Flat.Proof.Points
import Rust.Std.Spec
/-! # Entries and parts of slices that stand for points -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result Rust
variable {α β : Type} [Inhabited α] {R : α → β → Prop} {n : ℕ} {p : ℕ → β}

theorem Pt.at {s : Slice α} (h : Pt R s.val n p) (i : Usize) (hi : i.val < n) : s.index_usize i ⦃ x => R x (p i.val) ⦄ := by
  have hl : i.val < s.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem Pt.array_at {N : Usize} {s : Array α N} (h : Pt R s.val n p) (i : Usize) (hi : i.val < n) :
    s.index_usize i ⦃ x => R x (p i.val) ⦄ := by
  have hl : i.val < s.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem Pt.vec_at {v : alloc.vec.Vec α} (h : Pt R v.val n p) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ x => R x (p i.val) ⦄ := by
  have hl : i.val < v.val.length := h.1.symm ▸ hi
  step as ⟨x, hx⟩
  exact hx ▸ h.get hl
theorem Pt.deref {v : alloc.vec.Vec α} (h : Pt R v.val n p) : Pt R (alloc.vec.Vec.deref v).val n p := by rwa [deref_val]

theorem Pt.upTo {s : Slice α} (h : Pt R s.val n p) (b : Usize) (hb : b.val ≤ n) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index ⟨b⟩ s ⦃ r => Pt R r.val b.val p ⦄ := by
  have hl := h.1
  step as ⟨r, hr⟩
  rw [hr]; simpa [List.slice] using h.take hb
theorem Pt.from {s : Slice α} (h : Pt R s.val n p) (a : Usize) (ha : a.val ≤ n) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨a⟩ s ⦃ r =>
      Pt R r.val (n - a.val) fun i => p (a.val + i) ⦄ := by
  have hl := h.1
  step as ⟨r, hr⟩
  rw [hr]; exact h.drop _
theorem Pt.between {s : Slice α} (h : Pt R s.val n p) (a b : Usize) (ha : a.val ≤ b.val) (hb : b.val ≤ n) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨a, b⟩ s ⦃ r =>
      Pt R r.val (b.val - a.val) fun i => p (a.val + i) ⦄ := by
  have hl := h.1
  step as ⟨r, hr⟩
  rw [hr, List.slice]; exact (h.drop _).take (by omega)
theorem Pt.vec_upTo {v : alloc.vec.Vec α} (h : Pt R v.val n p) (b : Usize) (hb : b.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v ⟨b⟩ ⦃ r => Pt R r.val b.val p ⦄ :=
  Pt.upTo (s := v.slice) h b hb
theorem Pt.vec_from {v : alloc.vec.Vec α} (h : Pt R v.val n p) (a : Usize) (ha : a.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) v ⟨a⟩ ⦃ r =>
      Pt R r.val (n - a.val) fun i => p (a.val + i) ⦄ := Pt.from (s := v.slice) h a ha
/-- One more entry, where the list stands for the first values of one function. -/
theorem Pt.pushed {v : alloc.vec.Vec α} (h : Pt R v.val n p) (hn : n < 2 ^ 32 - 1) {x : α} (hx : R x (p n)) :
    v.push x ⦃ w => Pt R w.val (n + 1) p ⦄ := by
  have : v.val.length < Usize.max := by have := h.1; have := usize_big; omega
  step as ⟨w, hw⟩
  rw [hw]
  exact (h.push hx).congr fun j _ => by rw [Function.update_eq_self]

end Refine.Flat
