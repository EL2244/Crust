-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.Fp
import Rust.SeedEngine.Funs.Lanes
import Rust.SeedEngine.Funs.Large
import Rust.SeedEngine.Funs.Prime
import Rust.SeedEngine.Funs.Wire
import Rust.SeedEngine.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::pads::{impl core::ops::drop::Drop for seed_engine::pads::Pads}::drop]:
    Source: 'seed-engine/src/pads.rs' -/
def _root_.seed_engine.pads.Pads.Insts.CoreOpsDropDrop.drop
  (self : pads.Pads) : Result pads.Pads := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.given
  ok { self with given := v }

/-- Trait implementation: [seed_engine::pads::{impl core::ops::drop::Drop for seed_engine::pads::Pads}]
    Source: 'seed-engine/src/pads.rs' -/
@[reducible]
def _root_.seed_engine.pads.Pads.Insts.CoreOpsDropDrop : core.ops.drop.Drop pads.Pads := {
  drop := pads.Pads.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::pads::{seed_engine::pads::Pads}::new]: loop body 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.new_loop0.body
  (keys1 : keys.Keys) (others : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (keys.Keys × lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys1, states, block))
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block
        { start := 5#usize, «end» := 37#usize }
    let i ← Slice.index_usize others l
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) keys1.pairs i
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let block1 := index_mut_back s2
    let states1 ← lanes.States.absorb states l block1
    ok (cont (iter1, states1, block1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::new]: loop 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.new_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (others : Slice Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize) :
  Result (keys.Keys × lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, states1, block1) => pads.Pads.new_loop0.body keys1 others
      iter1 states1 block1)
    (iter, states, block)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::new]: loop body 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.new_loop1.body
  (i : Std.Usize) (others : Slice Std.Usize) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize)
  (given : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (lanes.States ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, given))
  | some l =>
    let me ← lift (UScalar.cast .U8 i)
    let i1 ← Slice.index_usize others l
    let other ← lift (UScalar.cast .U8 i1)
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block
        { start := 64#usize, «end» := 66#usize }
    if me < other
    then
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ me, other ]))
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let block1 := index_mut_back s2
      let states1 ← lanes.States.absorb states l block1
      let i2 ← room / 64#usize
      let i3 ← room + i2
      let i4 ← i3 + 1024#usize
      let v := alloc.vec.Vec.with_capacity Std.U8 i4
      let given1 ← alloc.vec.Vec.push given v
      ok (cont (iter1, states1, block1, given1))
    else
      let s1 ← lift (Array.to_slice (Array.make 2#usize [ other, me ]))
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let block1 := index_mut_back s2
      let states1 ← lanes.States.absorb states l block1
      let i2 ← room / 64#usize
      let i3 ← room + i2
      let i4 ← i3 + 1024#usize
      let v := alloc.vec.Vec.with_capacity Std.U8 i4
      let given1 ← alloc.vec.Vec.push given v
      ok (cont (iter1, states1, block1, given1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::new]: loop 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.new_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (others : Slice Std.Usize) (room : Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize)
  (given : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (lanes.States × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, states1, block1, given1) => pads.Pads.new_loop1.body i others
      room iter1 states1 block1 given1)
    (iter, states, block, given)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::new]:
    Source: 'seed-engine/src/pads.rs' -/
def _root_.seed_engine.pads.Pads.new
  (keys1 : keys.Keys) (others : Slice Std.Usize) (r : Std.Usize)
  (view : Array Std.U8 64#usize) (room : Std.Usize) :
  Result pads.Pads
  := do
  let states ← lanes.States.new
  let block := Array.repeat 136#usize 0#u8
  let a ← lanes.prefix (Rust.toStr "KMAC") (Rust.toStr "seed-engine/pad")
  let states1 ← lanes.States.start states a
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := 5#usize }
  let s1 ← lift (Array.to_slice lanes.KEY_HEAD)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i := Slice.len others
  let block1 := index_mut_back s2
  let (keys2, states2, block2) ←
    pads.Pads.new_loop0 { start := 0#usize, «end» := i } keys1 others states1
      block1
  let states3 ← lanes.States.permute states2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block2
      { «end» := 64#usize }
  let s4 ← lift (Array.to_slice keys2.name)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let block3 := index_mut_back1 s5
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block3
      { start := 66#usize, «end» := 68#usize }
  let i1 ← lift (UScalar.cast .U16 r)
  let a1 ← lift (core.num.U16.to_le_bytes i1)
  let s7 ← lift (Array.to_slice a1)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let block4 := index_mut_back2 s8
  let (s9, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block4
      { start := 68#usize, «end» := 132#usize }
  let s10 ← lift (Array.to_slice view)
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let block5 := index_mut_back3 s11
  let (s12, index_mut_back4) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) block5
      { start := 132#usize }
  let s13 ← lift (Array.to_slice lanes.INPUT_TAIL)
  let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
  let i2 := Slice.len others
  let given := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i2
  let i3 := Slice.len others
  let block6 := index_mut_back4 s14
  let (states4, given1) ←
    pads.Pads.new_loop1 { start := 0#usize, «end» := i3 } keys2.me others room
      states3 block6 given
  let a2 := Array.repeat 4#usize 0#usize
  ok { states := states4, given := given1, read := a2 }

/-- [seed_engine::pads::{seed_engine::pads::Pads}::covers]: loop body 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.covers_loop0.body
  (keys1 : keys.Keys) (these : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize)) (keys.Keys × lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys1, states, block))
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block
        { start := 5#usize, «end» := 37#usize }
    let i ← Slice.index_usize these l
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) keys1.covers i
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let block1 := index_mut_back s2
    let states1 ← lanes.States.absorb states l block1
    ok (cont (iter1, states1, block1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::covers]: loop 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.covers_loop0
  (iter : core.ops.range.Range Std.Usize) (keys1 : keys.Keys)
  (these : Slice Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize) :
  Result (keys.Keys × lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, states1, block1) => pads.Pads.covers_loop0.body keys1 these
      iter1 states1 block1)
    (iter, states, block)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::covers]: loop body 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.covers_loop1.body
  (v : alloc.vec.Vec Std.U32) (these : Slice Std.Usize) (room : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize)
  (given : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States × (Array
    Std.U8 136#usize) × (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (lanes.States ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (states, given))
  | some l =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block
        { start := 64#usize, «end» := 68#usize }
    let i ← Slice.index_usize these l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let block1 := index_mut_back s2
    let states1 ← lanes.States.absorb states l block1
    let i2 ← 8#usize * lanes.WORDS
    let i3 ← room + i2
    let v1 := alloc.vec.Vec.with_capacity Std.U8 i3
    let given1 ← alloc.vec.Vec.push given v1
    ok (cont (iter1, states1, block1, given1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::covers]: loop 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.covers_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (these : Slice Std.Usize) (room : Std.Usize) (states : lanes.States)
  (block : Array Std.U8 136#usize)
  (given : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (lanes.States × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, states1, block1, given1) => pads.Pads.covers_loop1.body v
      these room iter1 states1 block1 given1)
    (iter, states, block, given)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::covers]:
    Source: 'seed-engine/src/pads.rs' -/
def _root_.seed_engine.pads.Pads.covers
  (keys1 : keys.Keys) (label : Str) (these : Slice Std.Usize) (r : Std.Usize)
  (view : Array Std.U8 64#usize) (room : Std.Usize) :
  Result pads.Pads
  := do
  let states ← lanes.States.new
  let block := Array.repeat 136#usize 0#u8
  let a ← lanes.prefix (Rust.toStr "KMAC") label
  let states1 ← lanes.States.start states a
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block
      { «end» := 5#usize }
  let s1 ← lift (Array.to_slice lanes.KEY_HEAD)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let i := Slice.len these
  let block1 := index_mut_back s2
  let (keys2, states2, block2) ←
    pads.Pads.covers_loop0 { start := 0#usize, «end» := i } keys1 these states1
      block1
  let states3 ← lanes.States.permute states2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) block2
      { «end» := 64#usize }
  let s4 ← lift (Array.to_slice keys2.name)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let block3 := index_mut_back1 s5
  let i1 ← lift (UScalar.cast .U8 r)
  let block4 ← Array.update block3 68#usize i1
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block4
      { start := 69#usize, «end» := 133#usize }
  let s7 ← lift (Array.to_slice view)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let block5 := index_mut_back2 s8
  let (s9, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) block5
      { start := 133#usize }
  let s10 ← lift (Array.to_slice (Array.make 3#usize [ 0#u8, 1#u8, 132#u8 ]))
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let i2 := Slice.len these
  let given := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i2
  let i3 := Slice.len these
  let block6 := index_mut_back3 s11
  let (states4, given1) ←
    pads.Pads.covers_loop1 { start := 0#usize, «end» := i3 } keys2.crews these
      room states3 block6 given
  let a1 := Array.repeat 4#usize 0#usize
  ok { states := states4, given := given1, read := a1 }

/-- [seed_engine::pads::{seed_engine::pads::Pads}::next]: loop body 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.next_loop0_loop0_loop0.body
  (s : lanes.States) (l : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (block : Array Std.U8 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    136#usize)) (lanes.States × (Array Std.U8 136#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, block))
  | some w =>
    let i ← 8#usize * w
    let i1 ← 8#usize * w
    let i2 ← i1 + 8#usize
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block
        { start := i, «end» := i2 }
    let a ← Array.index_usize s.words w
    let i3 ← Array.index_usize a l
    let a1 ← lift (core.num.U64.to_le_bytes i3)
    let s2 ← lift (Array.to_slice a1)
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
    let block1 := index_mut_back s3
    ok (cont (iter1, block1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::next]: loop 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.next_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States) (l : Std.Usize)
  (block : Array Std.U8 136#usize) :
  Result (lanes.States × (Array Std.U8 136#usize))
  := do
  loop
    (fun (iter1, block1) => pads.Pads.next_loop0_loop0_loop0.body s l iter1
      block1)
    (iter, block)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::next]: loop body 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.next_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lanes.States ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (lanes.States × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, v))
  | some l =>
    let block := Array.repeat 136#usize 0#u8
    let (s1, block1) ←
      pads.Pads.next_loop0_loop0_loop0
        { start := 0#usize, «end» := lanes.WORDS } s l block
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v l
    let s2 ← lift (Array.to_slice block1)
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s2
    let v3 := index_mut_back v2
    ok (cont (iter1, s1, v3))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::next]: loop 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.next_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : lanes.States)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (lanes.States × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, s1, v1) => pads.Pads.next_loop0_loop0.body iter1 s1 v1)
    (iter, s, v)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::next]: loop body 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.next_loop0.body
  (lane : Std.Usize) (count : Std.Usize) (self : pads.Pads) :
  Result (ControlFlow pads.Pads (lanes.States × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) × (Array Std.Usize 4#usize)))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.given lane
  let i := alloc.vec.Vec.len v
  let i1 ← Array.index_usize self.read lane
  let i2 ← i1 + count
  if i < i2
  then
    let s ← lanes.States.permute self.states
    let i3 := alloc.vec.Vec.len self.given
    let (s1, v1) ←
      pads.Pads.next_loop0_loop0 { start := 0#usize, «end» := i3 } s self.given
    ok (cont { self with states := s1, given := v1 })
  else ok (done (self.states, self.given, self.read))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::next]: loop 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.next_loop0
  (self : pads.Pads) (lane : Std.Usize) (count : Std.Usize) :
  Result (lanes.States × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (Array
    Std.Usize 4#usize))
  := do
  loop
    (fun self1 => pads.Pads.next_loop0.body lane count self1)
    self

/-- [seed_engine::pads::{seed_engine::pads::Pads}::next]:
    Source: 'seed-engine/src/pads.rs' -/
def _root_.seed_engine.pads.Pads.next
  (self : pads.Pads) (lane : Std.Usize) (count : Std.Usize) :
  Result ((Slice Std.U8) × pads.Pads)
  := do
  let (s, v, a) ← pads.Pads.next_loop0 self lane count
  let i ← Array.index_usize a lane
  let i1 ← i + count
  let a1 ← Array.update a lane i1
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) v lane
  let i2 ← Array.index_usize a1 lane
  let i3 ← i2 - count
  let i4 ← Array.index_usize a1 lane
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v1
      { start := i3, «end» := i4 }
  ok (s1, { states := s, given := v, read := a1 })

/-- [seed_engine::pads::shorts]: loop body 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.shorts_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pad : Array Std.U32 64#usize) («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    64#usize) × Std.U32) ((Array Std.U32 64#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, «over»))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 2#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← lift (i7 &&& 3#u32)
    let i9 ← i8 <<< 8#i32
    let i10 ← lift (i3 ||| i9)
    let pad1 ← Array.update pad i i10
    let i11 ← fp.MOD - 1#u32
    let i12 ← Array.index_usize pad1 i
    let i13 ← lift (core.num.U32.wrapping_sub i11 i12)
    let over1 ← lift («over» ||| i13)
    ok (cont (iter1, pad1, over1))

/-- [seed_engine::pads::shorts]: loop 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.shorts_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (pad : Array Std.U32 64#usize) («over» : Std.U32) :
  Result ((Array Std.U32 64#usize) × Std.U32)
  := do
  loop
    (fun (iter1, pad1, over1) => pads.shorts_loop0.body bytes iter1 pad1 over1)
    (iter, pad, «over»)

/-- [seed_engine::pads::shorts]: loop body 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.shorts_loop1.body
  (iter : core.ops.range.Range Std.Usize) (pad : Array Std.U32 64#usize)
  (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    64#usize) × Std.Usize) ((Array Std.U32 64#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, kept))
  | some i =>
    let i1 ← Array.index_usize pad i
    let pad1 ← Array.update pad kept i1
    let i2 ← Array.index_usize pad1 i
    let i3 ← lift (core.num.U32.wrapping_sub i2 fp.MOD)
    let i4 ← i3 >>> 31#i32
    let i5 ← ct.open core.marker.CopyU32 i4
    let i6 ← lift (UScalar.cast .Usize i5)
    let kept1 ← kept + i6
    ok (cont (iter1, pad1, kept1))

/-- [seed_engine::pads::shorts]: loop 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.shorts_loop1
  (iter : core.ops.range.Range Std.Usize) (pad : Array Std.U32 64#usize)
  (kept : Std.Usize) :
  Result ((Array Std.U32 64#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, pad1, kept1) => pads.shorts_loop1.body iter1 pad1 kept1)
    (iter, pad, kept)

/-- [seed_engine::pads::shorts]: loop body 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.shorts_loop2.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← fp.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::shorts]: loop 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.shorts_loop2
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.shorts_loop2.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::shorts]: loop body 3:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.shorts_loop3.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← fp.sub i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::shorts]: loop 3:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.shorts_loop3
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.shorts_loop3.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::shorts]: loop body 4:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.shorts_loop4.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← fp.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::shorts]: loop 4:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.shorts_loop4
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.shorts_loop4.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::shorts]: loop body 5:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.shorts_loop5.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← fp.sub i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::shorts]: loop 5:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.shorts_loop5
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.shorts_loop5.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::shorts]:
    Source: 'seed-engine/src/pads.rs' -/
def _root_.seed_engine.pads.shorts
  (bytes : Slice Std.U8) (x : Slice Std.U32) (add : Bool) :
  Result (Std.Usize × (Slice Std.U32))
  := do
  let pad := Array.repeat 64#usize 0#u32
  let kept := Slice.len x
  let i := Slice.len x
  let (pad1, «over») ←
    pads.shorts_loop0 { start := 0#usize, «end» := i } bytes pad 0#u32
  let i1 ← «over» >>> 31#i32
  let i2 ← ct.open core.marker.CopyU32 i1
  if i2 = 1#u32
  then
    let i3 := Slice.len x
    let (pad2, kept1) ←
      pads.shorts_loop1 { start := 0#usize, «end» := i3 } pad1 0#usize
    if add
    then
      let x1 ← pads.shorts_loop2 { start := 0#usize, «end» := kept1 } x pad2
      ok (kept1, x1)
    else
      let x1 ← pads.shorts_loop3 { start := 0#usize, «end» := kept1 } x pad2
      ok (kept1, x1)
  else
    if add
    then
      let x1 ← pads.shorts_loop4 { start := 0#usize, «end» := kept } x pad1
      ok (kept, x1)
    else
      let x1 ← pads.shorts_loop5 { start := 0#usize, «end» := kept } x pad1
      ok (kept, x1)

/-- [seed_engine::pads::residues]: loop body 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.residues_loop0.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (pad : Array Std.U32 64#usize) («over» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    64#usize) × Std.U32) ((Array Std.U32 64#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, «over»))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i3 ||| i8)
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Slice.index_usize bytes i11
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← lift (i13 &&& 127#u32)
    let i15 ← i14 <<< 16#i32
    let i16 ← lift (i9 ||| i15)
    let pad1 ← Array.update pad i i16
    let i17 ← mldsa.ring.Q - 1#u32
    let i18 ← Array.index_usize pad1 i
    let i19 ← lift (core.num.U32.wrapping_sub i17 i18)
    let over1 ← lift («over» ||| i19)
    ok (cont (iter1, pad1, over1))

/-- [seed_engine::pads::residues]: loop 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.residues_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (pad : Array Std.U32 64#usize) («over» : Std.U32) :
  Result ((Array Std.U32 64#usize) × Std.U32)
  := do
  loop
    (fun (iter1, pad1, over1) => pads.residues_loop0.body bytes iter1 pad1
      over1)
    (iter, pad, «over»)

/-- [seed_engine::pads::residues]: loop body 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.residues_loop1.body
  (iter : core.ops.range.Range Std.Usize) (pad : Array Std.U32 64#usize)
  (kept : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    64#usize) × Std.Usize) ((Array Std.U32 64#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, kept))
  | some i =>
    let i1 ← Array.index_usize pad i
    let pad1 ← Array.update pad kept i1
    let i2 ← Array.index_usize pad1 i
    let i3 ← lift (core.num.U32.wrapping_sub i2 mldsa.ring.Q)
    let i4 ← i3 >>> 31#i32
    let i5 ← ct.open core.marker.CopyU32 i4
    let i6 ← lift (UScalar.cast .Usize i5)
    let kept1 ← kept + i6
    ok (cont (iter1, pad1, kept1))

/-- [seed_engine::pads::residues]: loop 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.residues_loop1
  (iter : core.ops.range.Range Std.Usize) (pad : Array Std.U32 64#usize)
  (kept : Std.Usize) :
  Result ((Array Std.U32 64#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, pad1, kept1) => pads.residues_loop1.body iter1 pad1 kept1)
    (iter, pad, kept)

/-- [seed_engine::pads::residues]: loop body 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.residues_loop2.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← mldsa.ring.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::residues]: loop 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.residues_loop2
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.residues_loop2.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::residues]: loop body 3:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.residues_loop3.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← mldsa.ring.sub i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::residues]: loop 3:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.residues_loop3
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.residues_loop3.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::residues]: loop body 4:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.residues_loop4.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← mldsa.ring.add i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::residues]: loop 4:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.residues_loop4
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.residues_loop4.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::residues]: loop body 5:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.residues_loop5.body
  (pad : Array Std.U32 64#usize) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← Array.index_usize pad i
    let i3 ← mldsa.ring.sub i1 i2
    let s ← Slice.update x i i3
    ok (cont (iter1, s))

/-- [seed_engine::pads::residues]: loop 5:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.residues_loop5
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U32)
  (pad : Array Std.U32 64#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, x1) => pads.residues_loop5.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::residues]:
    Source: 'seed-engine/src/pads.rs' -/
def _root_.seed_engine.pads.residues
  (bytes : Slice Std.U8) (x : Slice Std.U32) (add : Bool) :
  Result (Std.Usize × (Slice Std.U32))
  := do
  let pad := Array.repeat 64#usize 0#u32
  let kept := Slice.len x
  let i := Slice.len x
  let (pad1, «over») ←
    pads.residues_loop0 { start := 0#usize, «end» := i } bytes pad 0#u32
  let i1 ← «over» >>> 31#i32
  let i2 ← ct.open core.marker.CopyU32 i1
  if i2 = 1#u32
  then
    let i3 := Slice.len x
    let (pad2, kept1) ←
      pads.residues_loop1 { start := 0#usize, «end» := i3 } pad1 0#usize
    if add
    then
      let x1 ← pads.residues_loop2 { start := 0#usize, «end» := kept1 } x pad2
      ok (kept1, x1)
    else
      let x1 ← pads.residues_loop3 { start := 0#usize, «end» := kept1 } x pad2
      ok (kept1, x1)
  else
    if add
    then
      let x1 ← pads.residues_loop4 { start := 0#usize, «end» := kept } x pad1
      ok (kept, x1)
    else
      let x1 ← pads.residues_loop5 { start := 0#usize, «end» := kept } x pad1
      ok (kept, x1)

/-- [seed_engine::pads::RUN]
    Source: 'seed-engine/src/pads.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.pads.RUN : Std.Usize := 64#usize

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop body 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.add_loop0.body
  (pad : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Slice.index_usize pad i
    let (i2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) x
        i
    let i3 ← lift (i2 ^^^ i1)
    let x1 := index_mut_back i3
    ok (cont (iter1, x1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop 0:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.add_loop0
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U8)
  (pad : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, x1) => pads.Pads.add_loop0.body pad iter1 x1)
    (iter, x)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop body 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.add_loop1.body
  (lane : Std.Usize) (add : Bool) (self : pads.Pads)
  (x : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (ControlFlow (pads.Pads × (alloc.vec.Vec Std.U32) × Std.Usize)
    (pads.Pads × (alloc.vec.Vec Std.U32)))
  := do
  let i := alloc.vec.Vec.len x
  if «at» < i
  then
    let i1 := alloc.vec.Vec.len x
    let i2 ← i1 - «at»
    let count ←
      if i2 < pads.RUN
      then let i3 := alloc.vec.Vec.len x
           i3 - «at»
      else ok pads.RUN
    let i3 ← 3#usize * count
    let (s, self1) ← pads.Pads.next self lane i3
    let i4 ← «at» + count
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := «at», «end» := i4 }
    let (i5, s2) ← pads.residues s s1 add
    let at1 ← «at» + i5
    let x1 := index_mut_back s2
    ok (cont (self1, x1, at1))
  else ok (done (self, x))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop 1:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.add_loop1
  (self : pads.Pads) (lane : Std.Usize) (add : Bool)
  (x : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (pads.Pads × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (self1, x1, at1) => pads.Pads.add_loop1.body lane add self1 x1 at1)
    (self, x, «at»)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop body 3:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.add_loop2_loop0.body
  (lane : Std.Usize) (self : pads.Pads) (pad : Std.U64) :
  Result (ControlFlow (pads.Pads × Std.U64) (pads.Pads × Std.U64))
  := do
  let b ← prime.fits pad
  if b
  then ok (done (self, pad))
  else
    let (s, self1) ← pads.Pads.next self lane 8#usize
    let pad1 ← lanes.word s 0#usize
    ok (cont (self1, pad1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop 3:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.add_loop2_loop0
  (self : pads.Pads) (lane : Std.Usize) (pad : Std.U64) :
  Result (pads.Pads × Std.U64)
  := do
  loop
    (fun (self1, pad1) => pads.Pads.add_loop2_loop0.body lane self1 pad1)
    (self, pad)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop body 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.add_loop2.body
  (lane : Std.Usize) (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (self : pads.Pads) (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pads.Pads ×
    (alloc.vec.Vec Std.U64)) (pads.Pads × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, x))
  | some i =>
    let (s, self1) ← pads.Pads.next self lane 8#usize
    let pad ← lanes.word s 0#usize
    let (self2, pad1) ← pads.Pads.add_loop2_loop0 self1 lane pad
    let i1 ← lift (UScalar.cast .U128 pad1)
    let pad2 ← prime.reduce i1
    let i2 ←
      if add
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        prime.add i3 pad2
      else
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        prime.sub i3 pad2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) x
        i
    let x1 := index_mut_back i2
    ok (cont (iter1, self2, x1))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop 2:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.add_loop2
  (iter : core.ops.range.Range Std.Usize) (self : pads.Pads) (lane : Std.Usize)
  (add : Bool) (x : alloc.vec.Vec Std.U64) :
  Result (pads.Pads × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, self1, x1) => pads.Pads.add_loop2.body lane add iter1 self1
      x1)
    (iter, self, x)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop body 4:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.add_loop3.body
  (lane : Std.Usize) (add : Bool) (self : pads.Pads)
  (x : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (ControlFlow (pads.Pads × (alloc.vec.Vec Std.U32) × Std.Usize)
    (pads.Pads × (alloc.vec.Vec Std.U32)))
  := do
  let i := alloc.vec.Vec.len x
  if «at» < i
  then
    let i1 := alloc.vec.Vec.len x
    let i2 ← i1 - «at»
    let count ←
      if i2 < pads.RUN
      then let i3 := alloc.vec.Vec.len x
           i3 - «at»
      else ok pads.RUN
    let i3 ← 2#usize * count
    let (s, self1) ← pads.Pads.next self lane i3
    let i4 ← «at» + count
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) x { start := «at», «end» := i4 }
    let (i5, s2) ← pads.shorts s s1 add
    let at1 ← «at» + i5
    let x1 := index_mut_back s2
    ok (cont (self1, x1, at1))
  else ok (done (self, x))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop 4:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.add_loop3
  (self : pads.Pads) (lane : Std.Usize) (add : Bool)
  (x : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (pads.Pads × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (self1, x1, at1) => pads.Pads.add_loop3.body lane add self1 x1 at1)
    (self, x, «at»)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop body 5:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop_body]
def _root_.seed_engine.pads.Pads.add_loop4.body
  (lane : Std.Usize) (add : Bool) (self : pads.Pads)
  (x : alloc.vec.Vec Std.U64) («at» : Std.Usize) :
  Result (ControlFlow (pads.Pads × (alloc.vec.Vec Std.U64) × Std.Usize)
    (pads.Pads × (alloc.vec.Vec Std.U64)))
  := do
  let i := alloc.vec.Vec.len x
  if «at» < i
  then
    let (s, self1) ← pads.Pads.next self lane 8#usize
    let string ← lanes.word s 0#usize
    let i1 ← large.ROOM
    let b ← ct.open core.core.marker.CopyBool (string < i1)
    if b
    then
      let i2 ← lift (UScalar.cast .U128 string)
      let pad ← large.reduce i2
      let i3 ←
        if add
        then
          do
          let i4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
              x «at»
          large.add i4 pad
        else
          do
          let i4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
              x «at»
          large.sub i4 pad
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          x «at»
      let at1 ← «at» + 1#usize
      let x1 := index_mut_back i3
      ok (cont (self1, x1, at1))
    else ok (cont (self1, x, «at»))
  else ok (done (self, x))

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]: loop 5:
    Source: 'seed-engine/src/pads.rs' -/
@[rust_loop]
def _root_.seed_engine.pads.Pads.add_loop4
  (self : pads.Pads) (lane : Std.Usize) (add : Bool)
  (x : alloc.vec.Vec Std.U64) («at» : Std.Usize) :
  Result (pads.Pads × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (self1, x1, at1) => pads.Pads.add_loop4.body lane add self1 x1 at1)
    (self, x, «at»)

/-- [seed_engine::pads::{seed_engine::pads::Pads}::add]:
    Source: 'seed-engine/src/pads.rs' -/
def _root_.seed_engine.pads.Pads.add
  (self : pads.Pads) (lane : Std.Usize) (part : terms.Part) (add : Bool) :
  Result (pads.Pads × terms.Part)
  := do
  match part with
  | terms.Part.Bytes x =>
    let i := alloc.vec.Vec.len x
    let (pad, self1) ← pads.Pads.next self lane i
    let i1 := alloc.vec.Vec.len x
    let x1 ← pads.Pads.add_loop0 { start := 0#usize, «end» := i1 } x pad
    ok (self1, terms.Part.Bytes x1)
  | terms.Part.Values x =>
    let (self1, x1) ← pads.Pads.add_loop1 self lane add x 0#usize
    ok (self1, terms.Part.Values x1)
  | terms.Part.Wide x n =>
    let i := alloc.vec.Vec.len x
    let i1 ← wire.bytes i n
    let (pad, self1) ← pads.Pads.next self lane i1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let s1 ← wire.add_wide s pad n add
    let x1 := deref_mut_back s1
    ok (self1, terms.Part.Wide x1 n)
  | terms.Part.Primes x =>
    let i := alloc.vec.Vec.len x
    let (self1, x1) ←
      pads.Pads.add_loop2 { start := 0#usize, «end» := i } self lane add x
    ok (self1, terms.Part.Primes x1)
  | terms.Part.Short x =>
    let (self1, x1) ← pads.Pads.add_loop3 self lane add x 0#usize
    ok (self1, terms.Part.Short x1)
  | terms.Part.Large x =>
    let (self1, x1) ← pads.Pads.add_loop4 self lane add x 0#usize
    ok (self1, terms.Part.Large x1)

end seed_engine
