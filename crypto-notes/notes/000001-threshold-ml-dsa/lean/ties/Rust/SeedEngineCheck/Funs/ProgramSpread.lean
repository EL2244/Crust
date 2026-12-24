-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineCheck.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::spread::{seed_engine::program::Folds}::of_slot]:
    Source: 'seed-engine/src/program/spread.rs' -/
def _root_.seed_engine.program.spread.Folds.of_slot
  (self : program.Folds) (k1 : Std.Usize) : Result program.Folds := do
  let alone ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Alone)
      self.by_slot k1
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize alone.small
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize alone.whole
  let v2 ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.blocks
  let v3 ←
    alloc.vec.CloneVec.clone program.Place.Insts.CoreCloneClone self.levels
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ alone.common ] : Array
      program.Wire 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok
    {
      self
        with
        small := v,
        whole := v1,
        blocks := v2,
        levels := v3,
        last := (some (alone.mask, alone.opens)),
        tested := 1#usize,
        blinds := alone.blinds,
        further := ret,
        by_slot := (alloc.vec.Vec.new program.Alone),
        alone := true
    }

end seed_engine
