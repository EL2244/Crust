import Refine.Frazil.Proof.Batch.Base
/-! # The calls that read a run, give to it and stop it -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Script renaming vec → toVec
variable [X : seed_engine.Ext]

omit X in
theorem numbers_lt {v : alloc.vec.Vec Data} {i : Usize} (h : numbers v i ≠ []) : i.val < v.val.length := by
  by_contra c
  exact h (by rw [numbers, List.getElem?_eq_none (by omega)])
omit X in
theorem packedBits_lt {v : alloc.vec.Vec Data} {i : Usize} (h : packedBits v i ≠ []) : i.val < v.val.length := by
  by_contra c
  exact h (by rw [packedBits, List.getElem?_eq_none (by omega)])
omit X in
theorem numbers_spec (v : alloc.vec.Vec Data) (i : Usize) (h : i.val < v.val.length) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Data) v i >>= Data.wide) ⦃ s => s.val = numbers v i ⦄ := by
  step as ⟨d, hd⟩
  rw [numbers, List.getElem?_eq_getElem h, ← hd]
  cases d <;> simp [Data.wide, Shared0Slice.Insts.CoreDefaultDefault.default, alloc.vec.Vec.deref]
omit X in
theorem packedBits_spec (v : alloc.vec.Vec Data) (i : Usize) (h : i.val < v.val.length) :
    (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Data) v i >>= Data.words) ⦃ s => s.val = packedBits v i ⦄ := by
  step as ⟨d, hd⟩
  rw [packedBits, List.getElem?_eq_getElem h, ← hd]
  cases d <;> simp [Data.words, Shared0Slice.Insts.CoreDefaultDefault.default, alloc.vec.Vec.deref]
omit X in
theorem wide_spec (r : Run) (w : Wire) (h : w.val < r.store.points.val.length) : Run.wide r w ⦃ s => s.val = numbers r.store.points w ⦄ :=
  numbers_spec _ _ h
omit X in
theorem public_wide_spec (r : Run) (u : Public) (h : u.val < r.store.publics.val.length) :
    Run.public_wide r u ⦃ s => s.val = numbers r.store.publics u ⦄ := numbers_spec _ _ h
omit X in
theorem bits_spec (r : Run) (w : Wire) (h : w.val < r.store.points.val.length) : Run.bits r w ⦃ s => s.val = packedBits r.store.points w ⦄ :=
  packedBits_spec _ _ h
omit X in
theorem public_bits_spec (r : Run) (u : Public) (h : u.val < r.store.publics.val.length) :
    Run.public_bits r u ⦃ s => s.val = packedBits r.store.publics u ⦄ := packedBits_spec _ _ h

end Refine.Frazil.Batch
