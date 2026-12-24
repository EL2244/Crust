import Refine.Flat.Proof.Points
import Rust.Std.Spec
/-! # Parts of slices and vectors as points -/
namespace Refine.Flat
open Aeneas Aeneas.Std Result Aggregate.Iop
variable {α β : Type} [Inhabited α] {R : α → β → Prop} {n : ℕ} {p : ℕ → β}

theorem Pt.part {v : List α} (h : Pt R v n p) {i j : ℕ} (hj : j ≤ n) : Pt R (v.slice i j) (j - i) fun t => p (i + t) := by
  have := (h.drop i).take (a := j - i) (by omega)
  simpa [List.slice] using this
theorem slice_from {v : Slice α} (h : Pt R v.val n p) (i : Usize) (hi : i.val ≤ n) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := i } v
      ⦃ s => Pt R s.val (n - i.val) fun t => p (i.val + t) ⦄ := by
  have := h.1
  step as ⟨s, hs⟩
  exact hs ▸ h.drop _
theorem slice_to {v : Slice α} (h : Pt R v.val n p) (i : Usize) (hi : i.val ≤ n) :
    core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := i } v ⦃ s => Pt R s.val i.val p ⦄ := by
  have := h.1
  step as ⟨s, hs⟩
  simpa [hs] using h.part (i := 0) hi
theorem vec_from {v : alloc.vec.Vec α} (h : Pt R v.val n p) (i : Usize) (hi : i.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) v { start := i }
      ⦃ s => Pt R s.val (n - i.val) fun t => p (i.val + t) ⦄ := by
  have := h.1
  step as ⟨s, hs⟩
  exact hs ▸ h.drop _
theorem vec_to {v : alloc.vec.Vec α} (h : Pt R v.val n p) (i : Usize) (hi : i.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice α) v { «end» := i } ⦃ s => Pt R s.val i.val p ⦄ := by
  have := h.1
  step as ⟨s, hs⟩
  simpa [hs] using h.part (i := 0) hi
theorem vec_part {v : alloc.vec.Vec α} (h : Pt R v.val n p) (i j : Usize) (hi : i.val ≤ j.val) (hj : j.val ≤ n) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice α) v { start := i, «end» := j }
      ⦃ s => Pt R s.val (j.val - i.val) fun t => p (i.val + t) ⦄ := by
  have := h.1
  step as ⟨s, hs⟩
  exact hs ▸ h.part hj
theorem Pt.cast {v : List α} {m : ℕ} {q : ℕ → β} (h : Pt R v n p) (e : n = m) (f : ∀ i < m, p i = q i) : Pt R v m q :=
  (e ▸ h : Pt R v m p).congr f

end Refine.Flat
