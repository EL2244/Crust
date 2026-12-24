import Refine.LargeEngine.Proof.Poly.Same
/-! # Eight products side by side, and wipes -/
noncomputable section
namespace Refine.LargeEngine.Poly
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Polys
variable {W R : Type} [CommRing R] {I : poly.Word W} {φ : W → R}

/-- The scratch memory has its size. -/
def Roomy (r : poly.eight.Room W) : Prop := r.out.val.length = 512 ∧ r.room.val.length = 1024

variable (L : Polys.Laws (old I) φ)
include L
theorem zero_lanes : poly.eight.Lanes.Insts.CoreDefaultDefault.default I.coredefaultDefaultInst ⦃ r => ∀ l, cell φ l r = 0 ⦄ :=
  lanes_default L
theorem clone_lanes (a : poly.eight.Lanes W) :
    (poly.eight.Lanes.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst).clone a = ok a := lanes_clone L a
theorem add_lanes (a b : poly.eight.Lanes W) :
    poly.eight.Lanes.Insts.Large_enginePolyWord.add I a b ⦃ r => ∀ l < 8, cell φ l r = cell φ l a + cell φ l b ⦄ := Polys.lanes_add L a b
theorem mul_lanes (a b : poly.eight.Lanes W) :
    poly.eight.Lanes.Insts.Large_enginePolyWord.mul I a b ⦃ r => ∀ l < 8, cell φ l r = cell φ l a * cell φ l b ⦄ := Polys.lanes_mul L a b
theorem room_new : poly.eight.Room.new I ⦃ Roomy ⦄ := by
  unfold poly.eight.Room.new
  refine spec_bind (zero_lanes L) fun z _ => spec_bind (alloc.vec.from_elem_spec _ z _ (clone_lanes L z)) fun v hv =>
    spec_bind (zero_lanes L) fun z' _ => spec_bind (alloc.vec.from_elem_spec _ z' _ (clone_lanes L z')) fun v' hv' => ?_
  exact (spec_ok _).2 ⟨hv.2, hv'.2⟩
theorem room_lane (x : R) (room : poly.eight.Room W) (h : Roomy room) (t : Array (poly.eight.Lanes W) 512#usize)
    (a b : Array (poly.eight.Lanes W) 256#usize) {l : ℕ} (hl : l < 8) : poly.eight.Room.add I room t a b ⦃ room' r => Roomy room' ∧
      ev (cell φ l) x r = ev (cell φ l) x t + ev (cell φ l) x a * ev (cell φ l) x b ⦄ := by
  have M := L.lane hl
  unfold poly.eight.Room.add poly.eight.Room.add_loop
  rw [whole_eq]
  step as ⟨s, e0⟩
  step as ⟨s1, e1⟩
  step with lend_vec as ⟨s2, back, e2, hb⟩
  step with lend_vec as ⟨s3, back1, e3, hb1⟩
  refine spec_bind (whole_spec M x s s1 s2 s3 (by simp [e0]) (by simp [e1]) (by rw [e2, h.1]) (by rw [e3, h.2])) ?_
  rintro ⟨o, m⟩ ⟨lo, lm, ho⟩
  have lo' : (back o).val.length = 512 := by rw [hb, lo]
  refine spec_bind (alloc.vec.Vec.index_RangeTo_spec (back o) ⟨512#usize⟩ lo'.ge) fun u ⟨eu, lu⟩ => ?_
  have lu' : u.val.length = 512 := lu
  refine spec_bind (put_loop (cell φ l) (·.val) _ 0 (fun i => rd (cell φ l) t.val i + rd (cell φ l) u.val i) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => (spec_ok _).2 ⟨⟨lo', by rw [← h.2, ← e3, ← lm]; exact congrArg _ (hb1 m)⟩, ?_⟩
  · intro i it it' v _ hi e _ h
    simp only [poly.eight.Room.add_loop.body, e, bind_tc_ok]
    step with get_array (cell φ l) as ⟨p, hp⟩
    step with get_slice (cell φ l) as ⟨q, hq⟩
    step with add_lanes L as ⟨w, hw⟩
    step as ⟨y, hy⟩
    exact ⟨_, w, rfl, by simp [hy], by rw [hw l hl, hp, hq, h _ (by omega)]⟩
  · intro it it' v e
    simp [poly.eight.Room.add_loop.body, e]
  · rw [e0, e1, Array.val_to_slice, Array.val_to_slice] at ho
    rw [ev_congr (f := fun i => rd (cell φ l) t.val i + rd (cell φ l) o.val i) fun i hi => by
      rw [hr.2, if_pos (by simpa using hi), Nat.sub_zero, eu, rd_slice, if_pos (by simpa using hi), Nat.zero_add, hb], sm_add]
    exact congrArg _ ho
theorem room_add (x : R) (room : poly.eight.Room W) (h : Roomy room) (t : Array (poly.eight.Lanes W) 512#usize)
    (a b : Array (poly.eight.Lanes W) 256#usize) : poly.eight.Room.add I room t a b ⦃ room' r => Roomy room' ∧
      ∀ l < 8, ev (cell φ l) x r = ev (cell φ l) x t + ev (cell φ l) x a * ev (cell φ l) x b ⦄ :=
  spec_mono (spec_all (n := 8) (by norm_num) fun _ hl => room_lane L x room h t a b hl) fun ⟨_, _⟩ h =>
    ⟨(h 0 (by norm_num)).1, fun l hl => (h l hl).2⟩
theorem reduce_lanes {x : R} (root : modulusK x = 0) (a : Array (poly.eight.Lanes W) 512#usize) :
    poly.reduce (poly.eight.Lanes.Insts.Large_enginePolyWord I) a ⦃ r => ∀ l < 8, ev (cell φ l) x r = ev (cell φ l) x a ⦄ :=
  spec_all (by norm_num) fun _ hl => reduce_spec (L.lane hl) root a
/-- A wipe leaves zeros. -/
theorem wipe_lanes (s : Slice (poly.eight.Lanes W)) : Slice.Insts.ZeroizeZeroize.zeroize (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes I) s
    ⦃ r => r.val.length = s.val.length ∧ ∀ l i, rd (cell φ l) r.val i = 0 ⦄ := by
  obtain ⟨z, ez, hz⟩ := spec_imp_exists (zero_lanes L)
  have each (l : List (poly.eight.Lanes W)) : zeroize.each (zeroize.Zeroize.Blanket.zeroize (poly.eight.Lanes.Insts.ZeroizeDefaultIsZeroes I)) l =
      ok ⟨List.replicate l.length z, List.length_replicate⟩ := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [zeroize.each, ih, zeroize.Zeroize.Blanket.zeroize, ez, bind_tc_ok]; rfl
  simp only [Slice.Insts.ZeroizeZeroize.zeroize, each, bind_tc_ok]
  exact (spec_ok _).2 ⟨by simp, fun l i => by simpa using rd_replicate _ (hz l) i⟩
omit L in
theorem full_mut {T : Type} {N : Usize} (a : Array T N) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)) a () ⦃ s back =>
      s.val = a.val ∧ ∀ t : Slice T, t.val.length = N.val → (back t).val = t.val ⦄ := by
  unfold core.array.Array.index_mut
  have : (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice T)).index_mut a.to_slice () = ok (a.to_slice, fun s => s) := rfl
  rw [this, bind_tc_ok]
  exact (spec_ok _).2 ⟨by simp, fun t h => by simp [Array.from_slice, h]⟩
omit L in
theorem to_mut {T : Type} {N : Usize} (u : Array T N) (b : Usize) (hb : b.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) u ⟨b⟩ ⦃ s back =>
      s.val.length = b.val ∧ ∀ s' : Slice T, (back s').val = u.val.setSlice! 0 s'.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨b⟩ u.to_slice (by simpa using hb)) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨l, fun s' => ?_⟩
  simp [eb, Array.from_slice]
omit L in
theorem from_mut {T : Type} {N : Usize} (u : Array T N) (a : Usize) (ha : a.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice T)) u ⟨a⟩ ⦃ s back =>
      s.val.length = N.val - a.val ∧ ∀ s' : Slice T, (back s').val = u.val.setSlice! a.val s'.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ u.to_slice (by simpa using ha)) ?_
  rintro ⟨s, back⟩ ⟨e, l, eb⟩
  refine (spec_ok _).2 ⟨by simpa using l, fun s' => ?_⟩
  simp [eb, Array.from_slice]

end Refine.LargeEngine.Poly
