import Refine.ChainRelay.Abs
import Refine.Maps.All
import Rust.Std.Spec
/-! Closures over the items of a slice. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps

theorem usize_max (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, Usize.numBits, hw]
theorem top_eq : Spec.top = 18446744073709551615 := by decide

section
variable {T F : Type} (inst : core.ops.function.FnMut F T Bool) (f : F) (p : T → Bool) (s : Slice T)

theorem position_go {I} {it : core.iter.traits.iterator.Iterator I T} {a l} (ha : Yields it.next a l)
    (h : ∀ x ∈ l, inst.call_mut f x = ok (p x, f)) : ∀ i : Usize, i.val + l.length ≤ Usize.max →
    core.iter.traits.iterator.Iterator.position.go it inst a f i ⦃ r =>
      r.1.map (·.val) = (l.findIdx? p).map (i.val + ·) ⦄ := by
  induction ha with
  | nil e => intro i _; rw [core.iter.traits.iterator.Iterator.position.go]; simp [e]
  | @cons s s' x l e _ ih =>
    intro i hi
    rw [core.iter.traits.iterator.Iterator.position.go]
    have hx := h x (by simp)
    simp only [e, bind_tc_ok, List.findIdx?_cons]
    show (inst.call_mut f x >>= _) ⦃ _ ⦄
    rw [hx, bind_tc_ok]
    cases hp : p x
    · show (i + 1#usize >>= _) ⦃ _ ⦄
      simp only [List.length_cons] at hi
      step as ⟨j, hj⟩
      refine spec_mono (ih (fun y hy => h y (by simp [hy])) j (by omega)) fun r hr => ?_
      rw [hr, hj]; cases l.findIdx? p <;> simp; omega
    · simp

/-- iter().position(f) on a slice. -/
theorem position_spec (h : ∀ x ∈ s.val, inst.call_mut f x = ok (p x, f)) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position inst ⟨s, 0⟩ f ⦃ r =>
      r.1.map (·.val) = s.val.findIdx? p ⦄ :=
  spec_mono (position_go inst f p (yields_slice_zero s) h 0#usize (by simp)) fun r hr => by
    simpa using hr
/-- iter().any(f) on a slice. -/
theorem any_spec' (h : ∀ x ∈ s.val, inst.call_mut f x = ok (p x, f)) :
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst ⟨s, 0⟩ f ⦃ r => r.1 = s.val.any p ⦄ := by
  obtain ⟨a, e⟩ := Rust.any_spec (A := core.iter.traits.iterator.IteratorSliceIter T) (yields_slice_zero s) h
  simp [core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any, e]
/-- iter().filter(f).count() on a slice. -/
theorem count_spec (h : ∀ x ∈ s.val, inst.call_mut f x = ok (p x, f)) :
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (core.iter.traits.iterator.IteratorSliceIter T) inst ⟨⟨s, 0⟩, f⟩ ⦃ r => r.val = s.val.countP p ⦄ :=
  filter_count_spec p (yields_slice_zero s) h s.property
theorem iter_eq : core.slice.Slice.iter s = ok ⟨s, 0⟩ := rfl
theorem filter_eq (it) (a : core.slice.iter.Iter T) :
    core.iter.traits.iterator.Iterator.filter.default it inst a f = ok ⟨a, f⟩ := rfl
end

/-- position(f).unwrap_or(len) is the first place at which p holds, or the length. -/
theorem unwrap_findIdx {T : Type} (l : alloc.vec.Vec T) (p : T → Bool) (o : Option Usize)
    (h : o.map (·.val) = l.val.findIdx? p) : (core.option.Option.unwrap_or o l.len).val = l.val.findIdx p := by
  rw [List.findIdx_eq_getD_findIdx?, ← h]; cases o <;> simp [core.option.Option.unwrap_or]

end Refine.ChainRelay
