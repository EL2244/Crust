import Refine.SeedEngine.Proof.Ring.Defs
/-! # Ranges, pushed lists and sums over grids -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

section Ranges
variable {T : Type}
theorem len_val (s : Slice T) : (Slice.len s).val = s.val.length := by simp
theorem setSlice_len (l s : List T) (a : ℕ) : (l.setSlice! a s).length = l.length := by simp
theorem slice_from (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s { start := i } ⦃ r => r.val = s.val.drop i.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨i⟩ s h) fun _ e => e.1
theorem slice_to (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := i } ⦃ r => r.val = s.val.take i.val ⦄ :=
  spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨i⟩ s h) fun _ e => by simpa [List.slice] using e.1
theorem slice_to_lend (s : Slice T) (i : Usize) (h : i.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := i } ⦃ r back =>
      r.val = s.val.take i.val ∧ ∀ t, (back t).val = s.val.setSlice! 0 t.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨i⟩ s h) ?_
  rintro ⟨r, back⟩ ⟨e1, -, e2⟩
  exact ⟨by simpa [List.slice] using e1, e2⟩
theorem vec_from (s : alloc.vec.Vec T) (i : Usize) (h : i.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) s { start := i } ⦃ r => r.val = s.val.drop i.val ⦄ :=
  slice_from s.slice i h
theorem vec_to (s : alloc.vec.Vec T) (i : Usize) (h : i.val ≤ s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := i } ⦃ r => r.val = s.val.take i.val ⦄ :=
  slice_to s.slice i h
theorem array_rest {N : Usize} (a : Array T N) (i : Usize) (h : i.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice T)) a { start := i }
      ⦃ r => r.val = a.val.drop i.val ⦄ := by
  have := slice_from a.to_slice i (by simpa using h)
  simpa using this
theorem array_from_lend {N : Usize} (a : Array T N) (i : Usize) (h : i.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice T)) a { start := i }
      ⦃ r back => r.val = a.val.drop i.val ∧ ∀ t, (back t).val = a.val.setSlice! i.val t.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨i⟩ a.to_slice (by simpa using h)) ?_
  rintro ⟨r, back⟩ ⟨e1, -, e2⟩
  refine (spec_ok _).2 ⟨by simpa using e1, fun t => ?_⟩
  have := e2 t
  simp only [Array.from_slice]
  rw [dif_pos (by rw [this]; simp)]
  simpa using this
theorem array_to_lend {N : Usize} (a : Array T N) (i : Usize) (h : i.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := i }
      ⦃ r back => r.val = a.val.take i.val ∧ ∀ t, (back t).val = a.val.setSlice! 0 t.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨i⟩ a.to_slice (by simpa using h)) ?_
  rintro ⟨r, back⟩ ⟨e1, -, e2⟩
  refine (spec_ok _).2 ⟨by simpa [List.slice] using e1, fun t => ?_⟩
  have := e2 t
  simp only [Array.from_slice]
  rw [dif_pos (by rw [this]; simp)]
  simpa using this
theorem empty_ok (s : Slice T) : core.slice.Slice.is_empty s ⦃ r => (r = true ↔ s.val = []) ⦄ :=
  (spec_ok _).2 (by simp)

/-- l holds k items, which read as g. -/
def Pushed (f : T → R) (g : ℕ → R) (k : ℕ) (l : List T) : Prop := l.length = k ∧ ∀ j < k, rd f l j = g j
theorem pushed_nil (f : T → R) (g : ℕ → R) : Pushed f g 0 [] := ⟨rfl, by simp⟩
theorem Pushed.push {f : T → R} {g k l} (h : Pushed f g k l) {a : T} (ha : f a = g k) : Pushed f g (k + 1) (l ++ [a]) :=
  ⟨by simp [h.1], fun j hj => by
    rw [rd_push, h.1]
    split
    · next e => rw [e, ha]
    · exact h.2 j (by omega)⟩
theorem sm_set (f : T → R) (z : R) {d i : ℕ} (l : List T) (a : T) (hi : i < d) (hl : i < l.length) :
    sm z d (rd f (l.set i a)) = sm z d (rd f l) + (f a - rd f l i) * z ^ i := by
  rw [← sm_one (x := z) (f a - rd f l i) hi, ← sm_add]
  refine sm_congr fun j _ => ?_
  rw [rd_set]
  by_cases e : j = i
  · subst e; simp [hl]
  · simp [e]
theorem sm_take (f : T → R) (z : R) (d : ℕ) (l : List T) : sm z d (rd f (l.take d)) = sm z d (rd f l) :=
  sm_congr fun j hj => by rw [rd_take, if_pos hj]
end Ranges

theorem sum_grid {B : ℕ} (hB : 0 < B) (G : ℕ) (h : ℕ → ℕ → R) :
    ∑ i ∈ range (G * B), h (i / B) (i % B) = ∑ g ∈ range G, ∑ a ∈ range B, h g a := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    have ha := mem_range.1 ha
    rw [Nat.mul_comm G, Nat.mul_add_div hB, Nat.div_eq_of_lt ha, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.add_zero]
theorem pt_past (z : R) (m : ℕ) {count i : ℕ} (l : List U64) (h : count ≤ i) : pt z m count l i = 0 := if_neg (by omega)
theorem degree_le {m : ℕ} (h : Degree m) : 2 ≤ m ∧ m ≤ 8 := by rcases h with rfl | rfl | rfl <;> omega
/-- The planes of a group, lane by lane. -/
theorem planes_pt (L : Laws I φ) (z : R) {m count : ℕ} (points : Slice U64) (g : Usize) (out : Slice (Poly W)) (h0 : 0 < m)
    (ho : out.val.length = m) (hp : points.val.length = m * count) (hg : 256 * g.val ≤ count) :
    lam.planes I points g out ⦃ r => r.val.length = m ∧ ∀ a < 256, sm z m (rd (cell φ a) r.val) = pt z m count points.val (256 * g.val + a) ⦄ := by
  refine spec_mono (planes_spec L points g out (count := count) (by omega) (by rw [ho, hp]) hg) fun r h => ⟨h.1.trans ho, fun a ha => ?_⟩
  unfold pt
  split
  · next c => exact sm_congr fun i hi => by rw [h.2 i (by omega) a ha, if_pos c]
  · next c => exact sm_zero fun i hi => by rw [h.2 i (by omega) a ha, if_neg c]

end Refine.SeedEngine.Polys.Ring
