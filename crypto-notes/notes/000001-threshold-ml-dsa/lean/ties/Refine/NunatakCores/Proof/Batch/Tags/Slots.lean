import Refine.NunatakCores.Proof.Batch.Base
/-! # Reads of the slots of a layout -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
open Refine.SeedEngine.Batch.Proof (cell_spec)
variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan}

theorem slot_at (h : Lays p o A l P) (s : Usize) (hs : s.val < p.slots.val) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Slot) l.slots s ⦃ x => x = slot l s.val ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]
  exact cell_spec _ _ (h.slots.1 ▸ hs)
theorem pair_at {α β : Type} (f : α → β) (v : Array α 2#usize) {a c : β} (h : v.val.map f = [a, c]) :
    Array.index_usize v 0#usize ⦃ x => f x = a ⦄ ∧ Array.index_usize v 1#usize ⦃ x => f x = c ⦄ := by
  obtain ⟨x, z, e⟩ := List.length_eq_two.1 (show v.val.length = 2 from v.property)
  simp only [e, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  constructor
  · step as ⟨w, hw⟩; simp [hw, e, h.1]
  · step as ⟨w, hw⟩; simp [hw, e, h.2]
theorem runs_at (h : Lays p o A l P) {s : ℕ} (hs : s < p.slots.val) :
    Array.index_usize (slot l s).runs 0#usize ⦃ v => pairs v = runs p 1280 s ⦄ ∧
    Array.index_usize (slot l s).runs 1#usize ⦃ v => pairs v = runs p (block p) s ⦄ := pair_at pairs _ (h.lower hs).runs.1
theorem count_at (h : Lays p o A l P) {s : ℕ} (hs : s < p.slots.val) :
    Array.index_usize (slot l s).counts 1#usize ⦃ c => c.val = placesIn p 1 s ⦄ := (pair_at (fun a : Usize => a.val) _ (h.lower hs).runs.2).2
theorem places_le (p : Profile) (n s : ℕ) (hn : n ≤ 1536) : (inSlot p n s).length < 2 ^ 32 := by
  have := inSlot_length p n s; omega
theorem toSlot_length_at {T : Type} [Inhabited T] (p : Profile) (n s : ℕ) (all : List T) :
    (toSlot p n s all).length = all.length / n * (inSlot p n s).length := runs_length _ _ _ fun _ => List.length_map _
/-- The numbers at the places of slot s. -/
theorem gather_slot_at (W : Words64) (hp : Row p) (all : Slice U32) (n : Usize) (v : alloc.vec.Vec (Usize × Usize)) {s : ℕ} (hn : Sized p n.val)
    (hs : s < p.slots.val) (hv : pairs v = runs p n.val s) (ha : all.val.length < 2 ^ 32) :
    values.gather core.marker.CopyU32 all n v ⦃ r => nats r.val = toSlot p n.val s (nats all.val) ⦄ := by
  have m := hn.mem (.inl hp)
  have e := hp.spread_runs hn hs
  refine spec_mono (gather_spec W _ (fun _ => rfl) all n v (by rw [hv, e]; exact places_le _ _ _ (by simp at m; omega)) (by simp at m; omega) ha
    (hv ▸ hp.within hn hs)) fun r hr => ?_
  rw [hr, hv, e]
  exact gathered_map (fun x : U32 => x.val) rfl _ _ _
/-- The numbers of slot s, written at their places. -/
theorem scatter_slot_at (W : Words64) (hp : Row p) (all part : Slice U32) (n : Usize) (v : alloc.vec.Vec (Usize × Usize)) {s : ℕ} (hn : Sized p n.val)
    (hs : s < p.slots.val) (hv : pairs v = runs p n.val s) (ha : all.val.length < 2 ^ 32)
    (hl : all.val.length / n.val * (inSlot p n.val s).length ≤ part.val.length) :
    values.scatter core.marker.CopyU32 all n v part ⦃ r => nats r.val = fromSlot p n.val s (nats part.val) (nats all.val) ⦄ := by
  have m := hn.mem (.inl hp)
  have e := hp.spread_runs hn hs
  refine spec_mono (scatter_spec W _ (fun _ => rfl) all n v part (by rw [hv, e]; exact places_le _ _ _ (by simp at m; omega)) (by simp at m; omega) ha
    (hv ▸ hp.within hn hs) (by rw [hv, e]; exact inSlot_nodup ..) (by rwa [hv, e])) fun r hr => ?_
  rw [hr, hv, e]
  exact scattered_map (fun x : U32 => x.val) rfl _ _ _ _
/-- Takes vector i out of a list, and leaves the others. -/
theorem take_at {T β : Type} (v : alloc.vec.Vec (alloc.vec.Vec T)) (i : Usize) (hi : i.val < v.val.length)
    {f : alloc.vec.Vec T → alloc.vec.Vec (alloc.vec.Vec T) → Result β} {post : β → Prop}
    (hf : ∀ w : alloc.vec.Vec (alloc.vec.Vec T), w.val.length = v.val.length → (∀ j, j ≠ i.val → w.val[j]? = v.val[j]?) → f v.val[i.val] w ⦃ post ⦄) :
    (do let (a, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec T)) v i
        let (c, d) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) a
        f c (back d)) ⦃ post ⦄ := by
  step as ⟨a, back, ha, hb⟩
  simp only [core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, ha, hb]
  exact hf _ (by simp) fun j hj => by simp [List.getElem?_set_ne hj.symm]

end Refine.NunatakCores.Prep
