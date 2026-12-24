import Refine.Flat.Proof.Cuts
/-! # Parts of a point -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result Rust Aggregate.Iop
variable {α β : Type} [Inhabited α] {R : α → β → Prop} {n : ℕ} {p : ℕ → β}

theorem Pt.past {v : Slice α} (h : Pt R v.val n p) (a : Usize) (ha : a.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) v ⟨a⟩ ⦃ r =>
      Pt R r.val (n - a.val) fun i => p (a.val + i) ⦄ := by
  have hl := h.1
  step as ⟨r, hr, _⟩
  rw [hr]; exact h.drop _
theorem Pt.upto {v : Slice α} (h : Pt R v.val n p) (a : Usize) (ha : a.val ≤ n) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v ⟨a⟩ ⦃ r => Pt R r.val a.val p ⦄ := by
  have hl := h.1
  step as ⟨r, hr, _⟩
  rw [hr]; simpa [List.slice] using h.take ha
theorem Pt.vec_upto {v : alloc.vec.Vec α} (h : Pt R v.val n p) (a : Usize) (ha : a.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v ⟨a⟩ ⦃ r => Pt R r.val a.val p ⦄ :=
  Pt.upto (v := v.slice) h a ha
omit [Inhabited α] in
theorem copy_slice (i : core.clone.Clone α) (hi : ∀ x, i.clone x = ok x) (s : Slice α) :
    alloc.slice.Slice.to_vec i s ⦃ r => r.val = s.val ⦄ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := WP.spec_imp_exists (alloc.slice.Slice.to_vec_spec i s fun x _ => hi x)
  simp [e]
omit [Inhabited α] in
theorem copy_vec (i : core.clone.Clone α) (hi : ∀ x, i.clone x = ok x) (v : alloc.vec.Vec α) :
    alloc.vec.CloneVec.clone i v = ok v := by
  obtain ⟨s', e, h⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => hi x)
  simp [alloc.vec.CloneVec.clone, e, ← h]

end Refine.Flat
