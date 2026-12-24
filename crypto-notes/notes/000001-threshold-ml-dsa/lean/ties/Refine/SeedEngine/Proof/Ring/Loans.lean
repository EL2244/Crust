import Refine.SeedEngine.Proof.Ring.Defs
/-! # Loans of parts of arrays and vectors -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

variable {T : Type}
theorem setSlice_from (l t : List T) {k : ℕ} (hk : k ≤ l.length) (h : t.length = l.length - k) : l.setSlice! k t = l.take k ++ t := by
  simp only [List.setSlice!, h, min_self]
  rw [List.take_of_length_le h.le, List.drop_of_length_le (by omega), List.append_nil]
theorem setSlice_to (l t : List T) (h : t.length ≤ l.length) : l.setSlice! 0 t = t ++ l.drop t.length := by
  simp [List.setSlice!, min_eq_left h]
theorem array_from {N : Usize} (a : Array T N) (k : Usize) (h : k.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice T)) a { start := k } ⦃ s back =>
      s.val = a.val.drop k.val ∧ ∀ t : Slice T, t.val.length = N.val - k.val → (back t).val = a.val.take k.val ++ t.val ⦄ := by
  have l := len_array a
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := k } a.to_slice (by simpa [l] using h)) ?_
  rintro ⟨s, back⟩ ⟨e, -, e'⟩
  refine (spec_ok _).2 ⟨by simpa using e, fun t ht => ?_⟩
  have e2 : (back t).val = a.val.take k.val ++ t.val := by rw [e', to_slice_val, setSlice_from (k := k.val) _ _ (by omega) (by omega)]
  have e3 : (back t).val.length = N.val := by rw [e2]; simp; omega
  simp only [Array.from_slice, dif_pos e3]
  simpa using e2
theorem array_to {N : Usize} (a : Array T N) (k : Usize) (h : k.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := k } ⦃ s back =>
      s.val = a.val.take k.val ∧ ∀ t : Slice T, t.val.length = k.val → (back t).val = t.val ++ a.val.drop k.val ⦄ := by
  have l := len_array a
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := k } a.to_slice (by simpa [l] using h)) ?_
  rintro ⟨s, back⟩ ⟨e, -, e'⟩
  refine (spec_ok _).2 ⟨by simpa [List.slice] using e, fun t ht => ?_⟩
  have e2 : (back t).val = t.val ++ a.val.drop k.val := by rw [e', to_slice_val, setSlice_to _ _ (by omega), ht]
  have e3 : (back t).val.length = N.val := by rw [e2]; simp; omega
  simp only [Array.from_slice, dif_pos e3]
  simpa using e2
theorem array_head {N : Usize} (a : Array T N) (k : Usize) (h : k.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := k } ⦃ s =>
      s.val = a.val.take k.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := k } a.to_slice (by simpa [len_array a] using h))
    fun _ e => by simpa [List.slice] using e.1
theorem slice_part (s : Slice T) (a b : Usize) (h : a.val ≤ b.val) (hb : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } ⦃ r =>
      r.val = s.val.slice a.val b.val ∧ r.val.length = b.val - a.val ⦄ :=
  core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := a, «end» := b } s h hb
theorem whole_array {N : Usize} (a : Array T N) : lift (Array.to_slice a) ⦃ s => s.val = a.val ⦄ := (spec_ok _).2 (to_slice_val a)
theorem rd_repeat {N : Usize} {a : W} (h : φ a = 0) (j : ℕ) : rd φ (Array.repeat N a).val j = 0 := by
  rw [Array.repeat_val]; exact rd_replicate _ h j
theorem at_set {l : List T} {i : ℕ} (a : T) (h : i < l.length) : At (l.set i a) i a := List.getElem?_set_self h
theorem At.set_ne {l : List T} {i j : ℕ} {a : T} (h : At l i a) (b : T) (ne : j ≠ i) : At (l.set j b) i a := (List.getElem?_set_ne ne).trans h
theorem At.eq {l : List T} {i : ℕ} {a b : T} (h : At l i a) (h' : At l i b) : a = b := Option.some.inj (h.symm.trans h')

end Refine.SeedEngine.Polys.Ring
