-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRun.Types
import Rust.SeedEngineRun.Funs.RunState
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::run::sealed::{seed_engine::run::Run}::room_for_lists]:
    Source: 'seed-engine/src/run/sealed.rs' -/
def _root_.seed_engine.run.sealed.Run.room_for_lists (self : run.Run) : Result run.Run := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.lists
  let i ← self.done + 1#usize
  let (_, i1) ← program.sealed.Plan.sealers self.plan i
  let i2 ← i1 >>> self.me
  let i3 ← lift (i2 &&& 1#u32)
  if i3 = 1#u32
  then
    let i4 ← self.done + 1#usize
    let i5 ← program.Plan.sent self.plan i4 self.me
    let v1 := alloc.vec.Vec.with_capacity Std.U8 i5
    ok { self with lists := v1 }
  else ok { self with lists := v }

/-- [seed_engine::run::sealed::{seed_engine::run::Run}::seal]:
    Source: 'seed-engine/src/run/sealed.rs' -/
def _root_.seed_engine.run.sealed.Run.seal
  (self : run.Run) (keys1 : keys.Keys) (out : alloc.vec.Vec Std.U8) :
  Result (run.Run × (alloc.vec.Vec Std.U8))
  := do
  let r ← self.done + 1#usize
  let guards ← program.sealed.Plan.guards self.plan
  let (all, lists) ← program.sealed.Plan.sealers self.plan r
  let i ← all >>> self.me
  let i1 ← lift (i &&& 1#u32)
  let (z, out1) ←
    if i1 = 1#u32
    then
      do
      let tags ← sealed.Keys.tags_in keys1 r self.g guards
      let i2 ← sealed.rule.TAGS
      let b ← run.Run.holds self i2
      let read ←
        if b
        then
          do
          let v ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) tags
          ok (alloc.vec.Vec.len v)
        else ok 0#usize
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) tags
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v { «end» := read }
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
      let s2 ← sealed.add_stream guards r self.g self.me s s1
      let i3 ← lists >>> self.me
      let i4 ← lift (i3 &&& 1#u32)
      if i4 = 1#u32
      then
        let (a, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.sum
        let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut a)
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) tags
        let s4 := alloc.vec.Vec.deref v1
        let a1 ← sealed.sum s4
        let s5 ← lift (Array.to_slice a1)
        let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s5
        let a2 := to_slice_mut_back s6
        let z1 := deref_mut_back1 a2
        let out2 := deref_mut_back s2
        ok (z1, out2)
      else let out2 := deref_mut_back s2
           ok (self.sum, out2)
    else ok (self.sum, out)
  let i2 ← guards >>> self.me
  let i3 ← lift (i2 &&& 1#u32)
  if i3 = 1#u32
  then
    let out2 ← sealed.Keys.tags_out keys1 r self.g all out1
    ok ({ self with sum := z }, out2)
  else ok ({ self with sum := z }, out1)

/-- [seed_engine::run::sealed::{seed_engine::run::Run}::unsealed]:
    Source: 'seed-engine/src/run/sealed.rs' -/
def _root_.seed_engine.run.sealed.Run.unsealed
  (self : run.Run) (reply : Slice Std.U8) :
  Result (core.result.Result (Slice Std.U8) Abort)
  := do
  let i := Slice.len reply
  let i1 ← self.done + 1#usize
  let i2 ← program.sealed.Plan.sum_replied self.plan i1 self.me
  let rest ← i - i2
  let i3 := Slice.len reply
  if rest < i3
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
        { start := rest }
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.sum
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ← hash.same s s1
    if b
    then
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := rest }
      ok (core.result.Result.Ok s2)
    else
      let i4 ← sealed.rule.SUM
      let b1 ← run.Run.holds self i4
      if b1
      then ok (core.result.Result.Err Abort.Test)
      else
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» := rest }
        ok (core.result.Result.Ok s2)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := rest }
    ok (core.result.Result.Ok s)

end seed_engine
