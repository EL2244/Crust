import Refine.Frazil.Proof.Commit.Places
/-! # The private seeds of a sealed key -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.key (Share)
open Refine.SeedEngine.Proof

theorem seeds_spec (sh : Share) (own : sealed.Own) (m : items.Made) : sealed.seeds sh own m ⦃ r => r = seeded sh (bytes own.key.val) m ⦄ := by
  let seed a := arr 64#usize (fix _ (sealedSeed sh (bytes own.key.val) (bytes m.rid.val) a))
  have whole {T : Type} {N : Usize} (a : Array T N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice T)) a () = ok (a.to_slice, a.from_slice) := by
    simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFullSlice, Array.to_slice_mut]
  unfold sealed.seeds sealed.seeds_loop
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec items.Nonce) => v.val = m.nonces.val.mapIdx fun a x => if a < k then { x with seed := some (seed a) } else x)
    (fun v : alloc.vec.Vec items.Nonce => v.val = m.nonces.val.mapIdx fun a x => { x with seed := some (seed a) }) _ _ _ (by simp) ?_ ?_ ?_) fun v hv => ?_
  · exact List.ext_getElem (by simp) fun i _ _ => by simp
  · intro i it it' v hi e hv
    have hi : i.val < v.val.length := by simpa [hv] using hi
    simp only [sealed.seeds_loop.body, e, bind_tc_ok, lift, whole]
    refine spec_bind (prf_spec own.key "frazil/seed" _ ⟨by decide +kernel, by decide +kernel⟩) fun st hs => ?_
    simp only [uncurry_apply_pair]
    step with squeeze_array st _ hs as ⟨s', y, hy, _⟩
    step as ⟨x, back, hx, hb⟩
    have ey : (Array.repeat 64#usize 0#u8).from_slice y = seed i.val := by
      refine Aeneas.Std.Array.ext _ _ (bytes_injective ?_)
      rw [hy, bytes_arr, ofFn_fix _ _ (by simp [sealedSeed, Refine.Mldsa.read]), sealedSeed, ← cast8, ← cast16]
      simp [joined, parts, Array.make]
    refine ⟨_, rfl, ?_⟩
    rw [hb, ey, alloc.vec.Vec.set_val_eq, hx]
    refine List.ext_getElem (by simp [hv]) fun j a b => ?_
    simp only [hv, List.getElem_set, List.getElem_mapIdx]
    split
    · subst j; simp
    · exact if_congr (by omega) rfl rfl
  · intro it it' v e hv
    simp only [sealed.seeds_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hv.trans (List.ext_getElem (by simp) fun j a b => ?_)⟩
    simp only [List.getElem_mapIdx]
    exact if_pos (by simpa using a)
  · rw [spec_ok, seeded]
    congr 1
    exact alloc.vec.Vec.ext _ _ (by simp [hv, seed])

end Refine.Frazil.Proof
