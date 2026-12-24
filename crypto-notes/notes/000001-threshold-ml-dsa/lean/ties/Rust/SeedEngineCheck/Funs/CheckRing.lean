-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineCheck.Types
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.SliceDefault
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::ring::{impl core::ops::drop::Drop for seed_engine::check::ring::Side<W>}::drop]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.Insts.CoreOpsDropDrop.drop
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W) :
  Result (check.ring.Side W)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) self.y
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst) self.z
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) self.others
  ok { self with x := v, y := v1, z := a, others := v2 }

/-- Trait implementation: [seed_engine::check::ring::{impl core::ops::drop::Drop for seed_engine::check::ring::Side<W>}]
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.Side.Insts.CoreOpsDropDrop {W : Type} (lamWordInst : lam.Word W)
  : core.ops.drop.Drop (check.ring.Side W) := {
  drop := check.ring.Side.Insts.CoreOpsDropDrop.drop lamWordInst
}

/-- [seed_engine::check::ring::SHORT]
    Source: 'seed-engine/src/check/ring.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.ring.SHORT : Std.Usize := 64#usize

/-- [seed_engine::check::ring::{impl core::ops::drop::Drop for seed_engine::check::ring::Sums<W>}::drop]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Sums.Insts.CoreOpsDropDrop.drop
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Sums W) :
  Result (check.ring.Sums W)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      512#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) self.long
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      512#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) self.short
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) self.waiting
  ok { self with long := v, short := v1, waiting := v2 }

/-- Trait implementation: [seed_engine::check::ring::{impl core::ops::drop::Drop for seed_engine::check::ring::Sums<W>}]
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.Sums.Insts.CoreOpsDropDrop {W : Type} (lamWordInst : lam.Word W)
  : core.ops.drop.Drop (check.ring.Sums W) := {
  drop := check.ring.Sums.Insts.CoreOpsDropDrop.drop lamWordInst
}

/-- [seed_engine::check::ring::{seed_engine::check::ring::Sums<W>}::new]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Sums.new
  {W : Type} (lamWordInst : lam.Word W) (m : Std.Usize) :
  Result (check.ring.Sums W)
  := do
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      lamWordInst.coredefaultDefaultInst
  let a := Array.repeat 512#usize l
  let long1 ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a 1#usize
  let t ← lamWordInst.coredefaultDefaultInst.default
  let a1 := Array.repeat 512#usize t
  let short ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a1 m
  let a2 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a2 2#usize
  ok { long := long1, short, waiting := v, full := 0#usize }

/-- [seed_engine::check::ring::wait]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.wait_loop.body
  {W : Type} (lamWordInst : lam.Word W) (full : Std.Usize)
  (weight : Array W 256#usize) (rows : Slice (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (waiting : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    (lam.eight.Lanes W) 256#usize))) (Slice (Array (lam.eight.Lanes W)
    256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done waiting)
  | some c =>
    let (a, index_mut_back) ← Slice.index_mut_usize waiting 0#usize
    let i ← full + c
    let a1 ← lam.eight.put lamWordInst a i weight
    let waiting1 := index_mut_back a1
    let (a2, index_mut_back1) ← Slice.index_mut_usize waiting1 1#usize
    let i1 ← full + c
    let a3 ← Slice.index_usize rows c
    let a4 ← lam.eight.put lamWordInst a2 i1 a3
    let s := index_mut_back1 a4
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::wait]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.wait_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (waiting : Slice (Array (lam.eight.Lanes W) 256#usize)) (full : Std.Usize)
  (weight : Array W 256#usize) (rows : Slice (Array W 256#usize)) :
  Result (Slice (Array (lam.eight.Lanes W) 256#usize))
  := do
  loop
    (fun (iter1, waiting1) => check.ring.wait_loop.body lamWordInst full weight
      rows iter1 waiting1)
    (iter, waiting)

/-- [seed_engine::check::ring::wait]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.wait
  {W : Type} (lamWordInst : lam.Word W)
  (waiting : Slice (Array (lam.eight.Lanes W) 256#usize)) (full : Std.Usize)
  (weight : Array W 256#usize) (rows : Slice (Array W 256#usize)) :
  Result (Slice (Array (lam.eight.Lanes W) 256#usize))
  := do
  let i := Slice.len rows
  check.ring.wait_loop lamWordInst { start := 0#usize, «end» := i } waiting
    full weight rows

/-- [seed_engine::check::ring::add_short]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_short_loop0_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (weight : Array W 256#usize)
  (rows : Slice (Array W 256#usize)) (c : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (short : Slice (Array W 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    512#usize))) (Slice (Array W 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done short)
  | some a =>
    let (a1, index_mut_back) ← Slice.index_mut_usize short c
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice W)) a1 { start := a }
    let a2 ← Slice.index_usize rows c
    let t ← Array.index_usize a2 a
    let s1 ← lam.add_scaled lamWordInst s weight t
    let a3 := index_mut_back1 s1
    let s2 := index_mut_back a3
    ok (cont (iter1, s2))

/-- [seed_engine::check::ring::add_short]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_short_loop0_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (short : Slice (Array W 512#usize)) (weight : Array W 256#usize)
  (rows : Slice (Array W 256#usize)) (c : Std.Usize) :
  Result (Slice (Array W 512#usize))
  := do
  loop
    (fun (iter1, short1) => check.ring.add_short_loop0_loop0.body lamWordInst
      weight rows c iter1 short1)
    (iter, short)

/-- [seed_engine::check::ring::add_short]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_short_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (weight : Array W 256#usize)
  (rows : Slice (Array W 256#usize)) (lanes1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (short : Slice (Array W 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    512#usize))) (Slice (Array W 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done short)
  | some c =>
    let short1 ←
      check.ring.add_short_loop0_loop0 lamWordInst
        { start := 0#usize, «end» := lanes1 } short weight rows c
    ok (cont (iter1, short1))

/-- [seed_engine::check::ring::add_short]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_short_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (short : Slice (Array W 512#usize)) (weight : Array W 256#usize)
  (rows : Slice (Array W 256#usize)) (lanes1 : Std.Usize) :
  Result (Slice (Array W 512#usize))
  := do
  loop
    (fun (iter1, short1) => check.ring.add_short_loop0.body lamWordInst weight
      rows lanes1 iter1 short1)
    (iter, short)

/-- [seed_engine::check::ring::add_short]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.add_short
  {W : Type} (lamWordInst : lam.Word W) (short : Slice (Array W 512#usize))
  (weight : Array W 256#usize) (rows : Slice (Array W 256#usize))
  (lanes1 : Std.Usize) :
  Result (Slice (Array W 512#usize))
  := do
  let i := Slice.len rows
  check.ring.add_short_loop0 lamWordInst { start := 0#usize, «end» := i } short
    weight rows lanes1

/-- [seed_engine::check::ring::{seed_engine::check::ring::Sums<W>}::flush]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Sums.flush
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Sums W)
  (room : lam.eight.Room W) :
  Result ((check.ring.Sums W) × (lam.eight.Room W))
  := do
  if self.full = 8#usize
  then
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 512#usize)) self.long 0#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 256#usize)) self.waiting 0#usize
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 256#usize)) self.waiting 1#usize
    let (room1, a3) ← lam.eight.Room.add lamWordInst room a a1 a2
    let v := index_mut_back a3
    ok ({ self with long := v, full := 0#usize }, room1)
  else ok (self, room)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Sums<W>}::add]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Sums.add
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Sums W)
  (room : lam.eight.Room W) (weight : Array W 256#usize)
  (rows : Slice (Array W 256#usize)) (lanes1 : Std.Usize) :
  Result ((check.ring.Sums W) × (lam.eight.Room W))
  := do
  if lanes1 <= check.ring.SHORT
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.short)
    let s1 ← check.ring.add_short lamWordInst s weight rows lanes1
    let v := deref_mut_back s1
    ok ({ self with short := v }, room)
  else
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.waiting)
    let s1 ← check.ring.wait lamWordInst s self.full weight rows
    let i := Slice.len rows
    let i1 ← self.full + i
    let v := deref_mut_back s1
    check.ring.Sums.flush lamWordInst { self with waiting := v, full := i1 }
      room

/-- [seed_engine::check::ring::add_lanes]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_lanes_loop.body
  {W : Type} (lamWordInst : lam.Word W)
  (long1 : Array (lam.eight.Lanes W) 256#usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (parts : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some j =>
    let i ← j % m
    let a ← Slice.index_usize parts i
    let a1 ← lam.eight.take lamWordInst long1 j
    let a2 ← lam.plus lamWordInst a a1
    let i1 ← j % m
    let s ← Slice.update parts i1 a2
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::add_lanes]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_lanes_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Array W 256#usize))
  (long1 : Array (lam.eight.Lanes W) 256#usize) (m : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, parts1) => check.ring.add_lanes_loop.body lamWordInst long1 m
      iter1 parts1)
    (iter, parts)

/-- [seed_engine::check::ring::add_lanes]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.add_lanes
  {W : Type} (lamWordInst : lam.Word W) (parts : Slice (Array W 256#usize))
  (long1 : Array (lam.eight.Lanes W) 256#usize) :
  Result (Slice (Array W 256#usize))
  := do
  let m := Slice.len parts
  check.ring.add_lanes_loop lamWordInst { start := 0#usize, «end» := 8#usize }
    parts long1 m

/-- [seed_engine::check::ring::reduce_all]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.reduce_all_loop.body
  {W : Type} (lamWordInst : lam.Word W) (short : Slice (Array W 512#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let a ← Slice.index_usize short c
    let a1 ← lam.reduce lamWordInst a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::reduce_all]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.reduce_all_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (short : Slice (Array W 512#usize)) (out : alloc.vec.Vec (Array W 256#usize))
  :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.reduce_all_loop.body lamWordInst short
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::reduce_all]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.reduce_all
  {W : Type} (lamWordInst : lam.Word W) (short : Slice (Array W 512#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let i := Slice.len short
  let out := alloc.vec.Vec.with_capacity (Array W 256#usize) i
  let i1 := Slice.len short
  check.ring.reduce_all_loop lamWordInst { start := 0#usize, «end» := i1 }
    short out

/-- [seed_engine::check::ring::clear_from]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.clear_from_loop.body
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Array (lam.eight.Lanes W) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 256#usize)) (Array (lam.eight.Lanes W) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let a ← lam.zero lamWordInst
    let to1 ← lam.eight.put lamWordInst «to» j a
    ok (cont (iter1, to1))

/-- [seed_engine::check::ring::clear_from]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.clear_from_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Array (lam.eight.Lanes W) 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, to1) => check.ring.clear_from_loop.body lamWordInst iter1 to1)
    (iter, «to»)

/-- [seed_engine::check::ring::clear_from]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.clear_from
  {W : Type} (lamWordInst : lam.Word W)
  («to» : Array (lam.eight.Lanes W) 256#usize) (full : Std.Usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  check.ring.clear_from_loop lamWordInst { start := full, «end» := 8#usize }
    «to»

/-- [seed_engine::check::ring::{seed_engine::check::ring::Sums<W>}::total]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Sums.total
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Sums W)
  (room : lam.eight.Room W) (powers : Slice (Array W 256#usize)) :
  Result ((Array W 256#usize) × (check.ring.Sums W) × (lam.eight.Room W))
  := do
  let (a, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (lam.eight.Lanes W) 256#usize)) self.waiting 0#usize
  let a1 ← check.ring.clear_from lamWordInst a self.full
  let (a2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      (lam.eight.Lanes W) 512#usize)) self.long 0#usize
  let v := index_mut_back a1
  let a3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (lam.eight.Lanes W) 256#usize)) v 0#usize
  let a4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (lam.eight.Lanes W) 256#usize)) v 1#usize
  let (room1, a5) ← lam.eight.Room.add lamWordInst room a2 a3 a4
  let s := alloc.vec.Vec.deref self.short
  let parts ← check.ring.reduce_all lamWordInst s
  let v1 := index_mut_back1 a5
  let a6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
      (lam.eight.Lanes W) 512#usize)) v1 0#usize
  let long1 ←
    lam.reduce (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) a6
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts)
  let s2 ← check.ring.add_lanes lamWordInst s1 long1
  let parts1 := deref_mut_back s2
  let s3 := alloc.vec.Vec.deref parts1
  let out ← lam.dot lamWordInst powers s3
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) parts1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst)) long1
  ok (out, { self with long := v1, waiting := v }, room1)

/-- [seed_engine::check::ring::points]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.points
  (store1 : store.Store) (wire1 : Option program.Wire) :
  Result (Slice Std.U64)
  := do
  match wire1 with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | some a => let d ← store.Store.point store1 a
              store.Data.wide d

/-- [seed_engine::check::ring::shown]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.shown
  (store1 : store.Store) (line : program.Line) : Result (Slice Std.U64) := do
  match line.public with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | some a => let d ← store.Store.public store1 a
              store.Data.wide d

/-- [seed_engine::check::ring::sent_star]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.sent_star
  (store1 : store.Store) (line : program.Line) (all : Bool) :
  Result (Slice Std.U64)
  := do
  match line.form.star with
  | none => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
  | some wires =>
    match line.ring with
    | program.Ring.Bit => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.Residue =>
      Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.K => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.F => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.Z _ =>
      if all
      then store.Store.star store1 wires
      else Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.L _ => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.P => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.Six => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.Short =>
      Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.P26 => Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.Large =>
      Shared0Slice.Insts.CoreDefaultDefault.default Std.U64
    | program.Ring.Large6 =>
      Shared0Slice.Insts.CoreDefaultDefault.default Std.U64

/-- [seed_engine::check::ring::new_star]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.new_star
  (e : small.Small) (store1 : store.Store) (line : program.Line)
  (wanted : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  match line.form.star with
  | none => ok (alloc.vec.Vec.new Std.U64)
  | some p =>
    match line.ring with
    | program.Ring.Bit => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.Residue => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.K => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.F => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.Z n =>
      if wanted
      then
        let (left, right) := p
        let d ← store.Store.point store1 left
        let s ← store.Data.wide d
        let d1 ← store.Store.point store1 right
        let s1 ← store.Data.wide d1
        lam.star e s s1 n
      else ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.L _ => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.P => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.Six => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.Short => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.P26 => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.Large => ok (alloc.vec.Vec.new Std.U64)
    | program.Ring.Large6 => ok (alloc.vec.Vec.new Std.U64)

/-- [seed_engine::check::ring::either]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.either
  (a : Slice Std.U64) (b : Slice Std.U64) : Result (Slice Std.U64) := do
  let b1 ← core.slice.Slice.is_empty a
  if b1
  then ok b
  else ok a

/-- [seed_engine::check::ring::less_public]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.less_public
  {W : Type} (lamWordInst : lam.Word W) (values : Slice Std.U64)
  (g : Std.Usize) (row : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  let b ← core.slice.Slice.is_empty values
  if b
  then ok row
  else
    let i ← 256#usize * g
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) values
        { start := i }
    let a ← lam.read lamWordInst s
    lam.minus lamWordInst row a

/-- [seed_engine::check::ring::signed]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.signed
  {W : Type} (lamWordInst : lam.Word W) (a : Array W 256#usize)
  (b : Array W 256#usize) (add : Bool) :
  Result (Array W 256#usize)
  := do
  if add
  then lam.plus lamWordInst a b
  else lam.minus lamWordInst a b

/-- [seed_engine::check::ring::add_planes]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_planes_loop.body
  {W : Type} (lamWordInst : lam.Word W) (add : Bool)
  (x : Slice (Array W 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (row : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let a ← Slice.index_usize row c
    let a1 ← Slice.index_usize x c
    let a2 ← check.ring.signed lamWordInst a a1 add
    let s ← Slice.update row c a2
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::add_planes]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_planes_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (add : Bool) (row : Slice (Array W 256#usize))
  (x : Slice (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, row1) => check.ring.add_planes_loop.body lamWordInst add x
      iter1 row1)
    (iter, row)

/-- [seed_engine::check::ring::add_planes]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.add_planes
  {W : Type} (lamWordInst : lam.Word W) (part : Slice Std.U64) (g : Std.Usize)
  (add : Bool) (row : Slice (Array W 256#usize))
  (x : Slice (Array W 256#usize)) :
  Result ((Slice (Array W 256#usize)) × (Slice (Array W 256#usize)))
  := do
  let b ← core.slice.Slice.is_empty part
  if b
  then ok (row, x)
  else
    let x1 ← lam.planes lamWordInst part g x
    let i := Slice.len x1
    let row1 ←
      check.ring.add_planes_loop lamWordInst { start := 0#usize, «end» := i }
        add row x1
    ok (row1, x1)

/-- [seed_engine::check::ring::products]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.products_loop.body
  {W : Type} (lamWordInst : lam.Word W) (store1 : store.Store)
  (pairs : Slice (program.Wire × program.Wire)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Slice (Array W 256#usize))
  (x : Slice (Array W 256#usize)) (y : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize)) × (Slice (Array W 256#usize)) × (Slice (Array W 256#usize)))
    ((Slice (Array W 256#usize)) × (Slice (Array W 256#usize)) × (Slice (Array
    W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, x, y))
  | some t =>
    let (w, _) ← Slice.index_usize pairs t
    let d ← store.Store.point store1 w
    let s ← store.Data.wide d
    let x1 ← lam.planes lamWordInst s g x
    let (_, w1) ← Slice.index_usize pairs t
    let d1 ← store.Store.point store1 w1
    let s1 ← store.Data.wide d1
    let y1 ← lam.planes lamWordInst s1 g y
    let row1 ← lam.add_products lamWordInst row x1 y1
    ok (cont (iter1, row1, x1, y1))

/-- [seed_engine::check::ring::products]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.products_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (store1 : store.Store) (pairs : Slice (program.Wire × program.Wire))
  (g : Std.Usize) (row : Slice (Array W 256#usize))
  (x : Slice (Array W 256#usize)) (y : Slice (Array W 256#usize)) :
  Result ((Slice (Array W 256#usize)) × (Slice (Array W 256#usize)) × (Slice
    (Array W 256#usize)))
  := do
  loop
    (fun (iter1, row1, x1, y1) => check.ring.products_loop.body lamWordInst
      store1 pairs g iter1 row1 x1 y1)
    (iter, row, x, y)

/-- [seed_engine::check::ring::products]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.products
  {W : Type} (lamWordInst : lam.Word W) (store1 : store.Store)
  (pairs : Slice (program.Wire × program.Wire)) (g : Std.Usize)
  (row : Slice (Array W 256#usize)) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) :
  Result ((Slice (Array W 256#usize)) × (Slice (Array W 256#usize)) × (Slice
    (Array W 256#usize)))
  := do
  let a ← lam.zero lamWordInst
  let row1 ←
    core.slice.Slice.fill (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) row a
  let i := Slice.len pairs
  check.ring.products_loop lamWordInst { start := 0#usize, «end» := i } store1
    pairs g row1 x y

/-- [seed_engine::check::ring::least]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.least (a : Std.Usize) (b : Std.Usize) : Result Std.Usize := do
  if a < b
  then ok a
  else ok b

/-- [seed_engine::check::ring::rows]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.rows_loop.body
  {W : Type} (lamWordInst : lam.Word W) (m : Std.Usize) (i : Std.U8)
  (store1 : store.Store) (i1 : Std.Usize) (weights : Slice (Array W 256#usize))
  (linear : Slice Std.U64) (star : Slice Std.U64) (wire1 : Slice Std.U64)
  (pairs : Slice (program.Wire × program.Wire)) («public» : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sums : check.ring.Sums W)
  (room : lam.eight.Room W) (row : alloc.vec.Vec (Array W 256#usize))
  (x : alloc.vec.Vec (Array W 256#usize))
  (y : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.ring.Sums W) ×
    (lam.eight.Room W) × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec
    (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)))
    ((check.ring.Sums W) × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec
    (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, row, x, y))
  | some g =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut x)
    let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut y)
    let (s3, s4, s5) ← check.ring.products lamWordInst store1 pairs g s s1 s2
    let row1 := deref_mut_back s3
    let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut row1)
    let s7 ← lam.lower lamWordInst { m, low := i } s6
    let row2 := deref_mut_back3 s7
    let (s8, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut row2)
    let x1 := deref_mut_back1 s4
    let (s9, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut x1)
    let (s10, s11) ← check.ring.add_planes lamWordInst linear g true s8 s9
    let row3 := deref_mut_back4 s10
    let (s12, deref_mut_back6) ← lift (alloc.vec.Vec.deref_mut row3)
    let x2 := deref_mut_back5 s11
    let (s13, deref_mut_back7) ← lift (alloc.vec.Vec.deref_mut x2)
    let (s14, s15) ← check.ring.add_planes lamWordInst star g true s12 s13
    let row4 := deref_mut_back6 s14
    let (s16, deref_mut_back8) ← lift (alloc.vec.Vec.deref_mut row4)
    let x3 := deref_mut_back7 s15
    let (s17, deref_mut_back9) ← lift (alloc.vec.Vec.deref_mut x3)
    let (s18, s19) ← check.ring.add_planes lamWordInst wire1 g false s16 s17
    let row5 := deref_mut_back8 s18
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) row5 0#usize
    let a1 ← check.ring.less_public lamWordInst «public» g a
    let a2 ← Slice.index_usize weights g
    let row6 := index_mut_back a1
    let s20 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        W 256#usize)) row6 { «end» := m }
    let i2 ← 256#usize * g
    let i3 ← i1 - i2
    let i4 ← check.ring.least i3 256#usize
    let (sums1, room1) ← check.ring.Sums.add lamWordInst sums room a2 s20 i4
    let x4 := deref_mut_back9 s19
    let y1 := deref_mut_back2 s5
    ok (cont (iter1, sums1, room1, row6, x4, y1))

/-- [seed_engine::check::ring::rows]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.rows_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (i : Std.U8) (store1 : store.Store) (i1 : Std.Usize)
  (weights : Slice (Array W 256#usize)) (sums : check.ring.Sums W)
  (room : lam.eight.Room W) (row : alloc.vec.Vec (Array W 256#usize))
  (x : alloc.vec.Vec (Array W 256#usize))
  (y : alloc.vec.Vec (Array W 256#usize)) (linear : Slice Std.U64)
  (star : Slice Std.U64) (wire1 : Slice Std.U64)
  (pairs : Slice (program.Wire × program.Wire)) («public» : Slice Std.U64) :
  Result ((check.ring.Sums W) × (alloc.vec.Vec (Array W 256#usize)) ×
    (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)))
  := do
  loop
    (fun (iter1, sums1, room1, row1, x1, y1) => check.ring.rows_loop.body
      lamWordInst m i store1 i1 weights linear star wire1 pairs «public» iter1
      sums1 room1 row1 x1 y1)
    (iter, sums, room, row, x, y)

/-- [seed_engine::check::ring::rows]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.rows
  {W : Type} (lamWordInst : lam.Word W) (e : small.Small)
  (store1 : store.Store) (line : program.Line)
  (weights : Slice (Array W 256#usize)) (all : Bool) (sums : check.ring.Sums W)
  :
  Result (check.ring.Sums W)
  := do
  let room ← lam.eight.Room.new lamWordInst
  let a ← lam.zero lamWordInst
  let i ← 2#usize * e.m
  let i1 ← i - 1#usize
  let row ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a i1
  let a1 ← lam.zero lamWordInst
  let x ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a1 e.m
  let a2 ← lam.zero lamWordInst
  let y ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a2 e.m
  let sent ← check.ring.sent_star store1 line all
  let b ← core.slice.Slice.is_empty sent
  let made ← check.ring.new_star e store1 line (all && b)
  let linear ← check.ring.points store1 line.form.linear
  let s := alloc.vec.Vec.deref made
  let star ← check.ring.either sent s
  let wire1 ← check.ring.points store1 line.wire
  let i2 ← lift (UScalar.cast_fromBool .Usize all)
  let i3 := alloc.vec.Vec.len line.form.products
  let i4 ← i2 * i3
  let pairs ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      (program.Wire × program.Wire)) line.form.products { «end» := i4 }
  let «public» ← check.ring.shown store1 line
  let i5 ← core.num.Usize.div_ceil line.count 256#usize
  let (sums1, row1, x1, y1) ←
    check.ring.rows_loop lamWordInst { start := 0#usize, «end» := i5 } 
      e.m e.low store1 line.count weights sums room row x y linear star wire1
      pairs «public»
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) row1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) x1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) y1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) made
  ok sums1

/-- [seed_engine::check::ring::add_shifted]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_shifted_loop.body
  {W : Type} (lamWordInst : lam.Word W) (t : Array W 256#usize)
  (shift : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wide : Array W 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 512#usize))
    (Array W 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some a =>
    let i ← shift + a
    let t1 ← Array.index_usize wide i
    let t2 ← Array.index_usize t a
    let t3 ← lamWordInst.add t1 t2
    let i1 ← shift + a
    let a1 ← Array.update wide i1 t3
    ok (cont (iter1, a1))

/-- [seed_engine::check::ring::add_shifted]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_shifted_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (wide : Array W 512#usize) (t : Array W 256#usize) (shift : Std.Usize) :
  Result (Array W 512#usize)
  := do
  loop
    (fun (iter1, wide1) => check.ring.add_shifted_loop.body lamWordInst t shift
      iter1 wide1)
    (iter, wide)

/-- [seed_engine::check::ring::add_shifted]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.add_shifted
  {W : Type} (lamWordInst : lam.Word W) (wide : Array W 512#usize)
  (t : Array W 256#usize) (shift : Std.Usize) :
  Result (Array W 512#usize)
  := do
  check.ring.add_shifted_loop lamWordInst
    { start := 0#usize, «end» := 256#usize } wide t shift

/-- [seed_engine::check::ring::next]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.next
  {W : Type} (lamWordInst : lam.Word W) (v : Array W 256#usize)
  (t : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  let t1 ← lamWordInst.coredefaultDefaultInst.default
  let wide := Array.repeat 512#usize t1
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice W)) wide
      { «end» := 256#usize }
  let s1 ← lift (Array.to_slice v)
  let s2 ← core.slice.Slice.copy_from_slice lamWordInst.coremarkerCopyInst s s1
  let wide1 := index_mut_back s2
  let wide2 ← check.ring.add_shifted lamWordInst wide1 t 2#usize
  let wide3 ← check.ring.add_shifted lamWordInst wide2 t 5#usize
  let wide4 ← check.ring.add_shifted lamWordInst wide3 t 10#usize
  let sum ← lam.reduce lamWordInst wide4
  let out ← lam.zero lamWordInst
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice W)) out
      { «end» := 255#usize }
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice W)) sum
      { start := 1#usize }
  let s5 ←
    core.slice.Slice.copy_from_slice lamWordInst.coremarkerCopyInst s3 s4
  let out1 := index_mut_back1 s5
  let t2 ← Array.index_usize out1 1#usize
  let t3 ← Array.index_usize sum 0#usize
  let t4 ← lamWordInst.sub t2 t3
  let out2 ← Array.update out1 1#usize t4
  let t5 ← Array.index_usize out2 4#usize
  let t6 ← Array.index_usize sum 0#usize
  let t7 ← lamWordInst.sub t5 t6
  let out3 ← Array.update out2 4#usize t7
  let t8 ← Array.index_usize out3 9#usize
  let t9 ← Array.index_usize sum 0#usize
  let t10 ← lamWordInst.sub t8 t9
  let out4 ← Array.update out3 9#usize t10
  let t11 ← Array.index_usize out4 255#usize
  let t12 ← Array.index_usize sum 0#usize
  let t13 ← lamWordInst.sub t11 t12
  Array.update out4 255#usize t13

/-- [seed_engine::check::ring::gap]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.gap
  (m : Std.Usize) (other : Std.Usize) (k1 : Std.Usize) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 m)
  let i1 ← i >>> k1
  let i2 ← lift (i1 &&& 1#u64)
  let i3 ← lift (UScalar.cast .U64 other)
  let i4 ← i3 >>> k1
  let i5 ← lift (i4 &&& 1#u64)
  ok (core.num.U64.wrapping_sub i2 i5)

/-- [seed_engine::check::ring::node]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.node_loop.body
  {W : Type} (lamWordInst : lam.Word W) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 m)
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    let t ← lamWordInst.of i3
    let a ← Array.update out i t
    ok (cont (iter1, a))

/-- [seed_engine::check::ring::node]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.node_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (out : Array W 256#usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, out1) => check.ring.node_loop.body lamWordInst m iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::node]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.node
  {W : Type} (lamWordInst : lam.Word W) (m : Std.Usize) :
  Result (Array W 256#usize)
  := do
  let out ← lam.zero lamWordInst
  check.ring.node_loop lamWordInst { start := 0#usize, «end» := 4#usize } m out

/-- [seed_engine::check::ring::times_gap]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.times_gap_loop.body
  {W : Type} (lamWordInst : lam.Word W) (v : Array W 256#usize) (i : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wide : Array W 260#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 260#usize))
    (Array W 260#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some k1 =>
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice W)) wide
        { start := k1 }
    let i1 ← check.ring.gap i m k1
    let t ← lamWordInst.of i1
    let s1 ← lam.add_scaled lamWordInst s v t
    let wide1 := index_mut_back s1
    ok (cont (iter1, wide1))

/-- [seed_engine::check::ring::times_gap]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.times_gap_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : Array W 256#usize) (i : Std.Usize) (m : Std.Usize)
  (wide : Array W 260#usize) :
  Result (Array W 260#usize)
  := do
  loop
    (fun (iter1, wide1) => check.ring.times_gap_loop.body lamWordInst v i m
      iter1 wide1)
    (iter, wide)

/-- [seed_engine::check::ring::times_gap]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.times_gap
  {W : Type} (lamWordInst : lam.Word W) (v : Array W 256#usize) (i : Std.Usize)
  (m : Std.Usize) :
  Result (Array W 256#usize)
  := do
  let t ← lamWordInst.coredefaultDefaultInst.default
  let wide := Array.repeat 260#usize t
  let wide1 ←
    check.ring.times_gap_loop lamWordInst
      { start := 0#usize, «end» := 4#usize } v i m wide
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut v)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice W)) wide1
      { «end» := 256#usize }
  let s2 ← core.slice.Slice.copy_from_slice lamWordInst.coremarkerCopyInst s s1
  ok (to_slice_mut_back s2)

/-- [seed_engine::check::ring::times_gaps]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.times_gaps_loop.body
  {W : Type} (lamWordInst : lam.Word W) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize))
    (Array W 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some m =>
    if m != i
    then let v1 ← check.ring.times_gap lamWordInst v i m
         ok (cont (iter1, v1))
    else ok (cont (iter1, v))

/-- [seed_engine::check::ring::times_gaps]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.times_gaps_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : Array W 256#usize) (i : Std.Usize) :
  Result (Array W 256#usize)
  := do
  loop
    (fun (iter1, v1) => check.ring.times_gaps_loop.body lamWordInst i iter1 v1)
    (iter, v)

/-- [seed_engine::check::ring::times_gaps]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.times_gaps
  {W : Type} (lamWordInst : lam.Word W) (v : Array W 256#usize) (i : Std.Usize)
  (b : Std.Usize) :
  Result (Array W 256#usize)
  := do
  check.ring.times_gaps_loop lamWordInst { start := 0#usize, «end» := b } v i

/-- [seed_engine::check::ring::denominators]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.denominators_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (below : alloc.vec.Vec (Array W 256#usize))
  (before : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize)) × (alloc.vec.Vec (Array W 256#usize))) ((alloc.vec.Vec (Array
    W 256#usize)) × (alloc.vec.Vec (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (below, before))
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) below i
    let a1 ← check.ring.times_gaps lamWordInst a i b
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) before i
    let below1 := index_mut_back a1
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) below1 i
    let a4 ← lam.times lamWordInst a2 a3
    let i1 ← i + 1#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) before i1
    let before1 := index_mut_back1 a4
    ok (cont (iter1, below1, before1))

/-- [seed_engine::check::ring::denominators]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.denominators_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (below : alloc.vec.Vec (Array W 256#usize))
  (before : alloc.vec.Vec (Array W 256#usize)) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W
    256#usize)))
  := do
  loop
    (fun (iter1, below1, before1) => check.ring.denominators_loop0.body
      lamWordInst b iter1 below1 before1)
    (iter, below, before)

/-- [seed_engine::check::ring::denominators]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.denominators_loop1.body
  {W : Type} (lamWordInst : lam.Word W) (b : Std.Usize)
  (below : alloc.vec.Vec (Array W 256#usize))
  (before : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (rest : Array W 256#usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array W 256#usize) ×
    (alloc.vec.Vec (Array W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← b - 1#usize
    let i1 ← i - j
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) before i1
    let a1 ← lam.times lamWordInst rest a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out i1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) below i1
    let rest1 ← lam.times lamWordInst rest a2
    let out1 := index_mut_back a1
    ok (cont (iter1, rest1, out1))

/-- [seed_engine::check::ring::denominators]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.denominators_loop1
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (below : alloc.vec.Vec (Array W 256#usize))
  (before : alloc.vec.Vec (Array W 256#usize)) (rest : Array W 256#usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, rest1, out1) => check.ring.denominators_loop1.body lamWordInst
      b below before iter1 rest1 out1)
    (iter, rest, out)

/-- [seed_engine::check::ring::denominators]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.denominators
  {W : Type} (lamWordInst : lam.Word W) (b : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let a ← check.ring.node lamWordInst 1#usize
  let below ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a b
  let a1 ← check.ring.node lamWordInst 1#usize
  let i ← b + 1#usize
  let before ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a1 i
  let (below1, before1) ←
    check.ring.denominators_loop0 lamWordInst { start := 0#usize, «end» := b }
      b below before
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
      256#usize)) before1 b
  let rest ← lam.inverse lamWordInst a2 n
  let a3 ← lam.zero lamWordInst
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a3 b
  check.ring.denominators_loop1 lamWordInst { start := 0#usize, «end» := b } b
    below1 before1 rest out

/-- [seed_engine::check::ring::basis]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.basis_loop0.body
  {W : Type} (lamWordInst : lam.Word W) («at» : Array W 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) (run1 : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize)) × (Array W 256#usize)) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i - 1#usize
    let a ← check.ring.node lamWordInst i1
    let a1 ← lam.minus lamWordInst «at» a
    let run2 ← lam.times lamWordInst run1 a1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out i
    let a3 ← lam.times lamWordInst a2 run2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out i
    let out1 := index_mut_back a3
    ok (cont (iter1, out1, run2))

/-- [seed_engine::check::ring::basis]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.basis_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («at» : Array W 256#usize) (out : alloc.vec.Vec (Array W 256#usize))
  (run1 : Array W 256#usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1, run2) => check.ring.basis_loop0.body lamWordInst «at»
      iter1 out1 run2)
    (iter, out, run1)

/-- [seed_engine::check::ring::basis]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.basis_loop1.body
  {W : Type} (lamWordInst : lam.Word W) («at» : Array W 256#usize)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) (run1 : Array W 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize)) × (Array W 256#usize)) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← b - j
    let a ← check.ring.node lamWordInst i
    let a1 ← lam.minus lamWordInst «at» a
    let run2 ← lam.times lamWordInst run1 a1
    let i1 ← b - 1#usize
    let i2 ← i1 - j
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out i2
    let a3 ← lam.times lamWordInst a2 run2
    let i3 ← b - 1#usize
    let i4 ← i3 - j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out i4
    let out1 := index_mut_back a3
    ok (cont (iter1, out1, run2))

/-- [seed_engine::check::ring::basis]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.basis_loop1
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («at» : Array W 256#usize) (b : Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) (run1 : Array W 256#usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1, run2) => check.ring.basis_loop1.body lamWordInst «at» b
      iter1 out1 run2)
    (iter, out, run1)

/-- [seed_engine::check::ring::basis]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.basis
  {W : Type} (lamWordInst : lam.Word W) (under : Slice (Array W 256#usize))
  («at» : Array W 256#usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let b := Slice.len under
  let out ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) under
  let run1 ← check.ring.node lamWordInst 1#usize
  let out1 ←
    check.ring.basis_loop0 lamWordInst { start := 1#usize, «end» := b } «at»
      out run1
  let run2 ← check.ring.node lamWordInst 1#usize
  check.ring.basis_loop1 lamWordInst { start := 1#usize, «end» := b } «at» b
    out1 run2

/-- [seed_engine::check::ring::places]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.places_loop.body
  {W : Type} (lamWordInst : lam.Word W) (v : Slice (Array W 256#usize))
  (size : Std.Usize) (block : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Array (lam.eight.Lanes W) 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (lam.eight.Lanes W) 256#usize)) (Array (lam.eight.Lanes W) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some l =>
    let i1 ← block * size
    let i2 ← i1 + i
    let «at» ← i2 + l
    let i3 ← i + l
    if i3 < size
    then
      let i4 := Slice.len v
      if «at» < i4
      then
        let a ← Slice.index_usize v «at»
        let to1 ← lam.eight.put lamWordInst «to» l a
        ok (cont (iter1, to1))
      else
        let a ← lam.zero lamWordInst
        let to1 ← lam.eight.put lamWordInst «to» l a
        ok (cont (iter1, to1))
    else
      let a ← lam.zero lamWordInst
      let to1 ← lam.eight.put lamWordInst «to» l a
      ok (cont (iter1, to1))

/-- [seed_engine::check::ring::places]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.places_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : Slice (Array W 256#usize)) (size : Std.Usize) (block : Std.Usize)
  (i : Std.Usize) («to» : Array (lam.eight.Lanes W) 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  loop
    (fun (iter1, to1) => check.ring.places_loop.body lamWordInst v size block i
      iter1 to1)
    (iter, «to»)

/-- [seed_engine::check::ring::places]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.places
  {W : Type} (lamWordInst : lam.Word W) (v : Slice (Array W 256#usize))
  (size : Std.Usize) (block : Std.Usize) (i : Std.Usize)
  («to» : Array (lam.eight.Lanes W) 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  check.ring.places_loop lamWordInst { start := 0#usize, «end» := 8#usize } v
    size block i «to»

/-- [seed_engine::check::ring::all_places]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.all_places_loop.body
  {W : Type} (lamWordInst : lam.Word W) (v : Slice (Array W 256#usize))
  (size : Std.Usize) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    (lam.eight.Lanes W) 256#usize))) (Slice (Array (lam.eight.Lanes W)
    256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some m =>
    let (a, index_mut_back) ← Slice.index_mut_usize «to» m
    let a1 ← check.ring.places lamWordInst v size m i a
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::all_places]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.all_places_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : Slice (Array W 256#usize)) (size : Std.Usize) (i : Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (Slice (Array (lam.eight.Lanes W) 256#usize))
  := do
  loop
    (fun (iter1, to1) => check.ring.all_places_loop.body lamWordInst v size i
      iter1 to1)
    (iter, «to»)

/-- [seed_engine::check::ring::all_places]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.all_places
  {W : Type} (lamWordInst : lam.Word W) (v : Slice (Array W 256#usize))
  (size : Std.Usize) (i : Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (Slice (Array (lam.eight.Lanes W) 256#usize))
  := do
  let i1 := Slice.len «to»
  check.ring.all_places_loop lamWordInst { start := 0#usize, «end» := i1 } v
    size i «to»

/-- [seed_engine::check::ring::add_pairs]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_pairs_loop.body
  {W : Type} (lamWordInst : lam.Word W)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (room : lam.eight.Room W)
  (both : Slice (Array (lam.eight.Lanes W) 256#usize))
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (Slice (Array (lam.eight.Lanes W) 256#usize)) × (Slice (Array
    (lam.eight.Lanes W) 512#usize))) ((lam.eight.Room W) × (Slice (Array
    (lam.eight.Lanes W) 256#usize)) × (Slice (Array (lam.eight.Lanes W)
    512#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, both, sums))
  | some n =>
    let a ← Slice.index_usize left m
    let a1 ← Slice.index_usize left n
    let a2 ←
      lam.plus (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) a a1
    let both1 ← Slice.update both 0#usize a2
    let a3 ← Slice.index_usize right m
    let a4 ← Slice.index_usize right n
    let a5 ←
      lam.plus (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) a3 a4
    let both2 ← Slice.update both1 1#usize a5
    let i ← m * b
    let i1 ← i + n
    let (a6, index_mut_back) ← Slice.index_mut_usize sums i1
    let a7 ← Slice.index_usize both2 0#usize
    let a8 ← Slice.index_usize both2 1#usize
    let (room1, a9) ← lam.eight.Room.add lamWordInst room a6 a7 a8
    let s := index_mut_back a9
    ok (cont (iter1, room1, both2, s))

/-- [seed_engine::check::ring::add_pairs]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_pairs_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (room : lam.eight.Room W)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize)
  (both : Slice (Array (lam.eight.Lanes W) 256#usize))
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) (b : Std.Usize) :
  Result ((lam.eight.Room W) × (Slice (Array (lam.eight.Lanes W) 256#usize)) ×
    (Slice (Array (lam.eight.Lanes W) 512#usize)))
  := do
  loop
    (fun (iter1, room1, both1, sums1) => check.ring.add_pairs_loop.body
      lamWordInst left right m b iter1 room1 both1 sums1)
    (iter, room, both, sums)

/-- [seed_engine::check::ring::add_pairs]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.add_pairs
  {W : Type} (lamWordInst : lam.Word W) (room : lam.eight.Room W)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize)
  (both : Slice (Array (lam.eight.Lanes W) 256#usize))
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) :
  Result ((lam.eight.Room W) × (Slice (Array (lam.eight.Lanes W) 256#usize)) ×
    (Slice (Array (lam.eight.Lanes W) 512#usize)))
  := do
  let b := Slice.len left
  let i ← m * b
  let i1 ← i + m
  let (a, index_mut_back) ← Slice.index_mut_usize sums i1
  let a1 ← Slice.index_usize left m
  let a2 ← Slice.index_usize right m
  let (room1, a3) ← lam.eight.Room.add lamWordInst room a a1 a2
  let i2 ← m + 1#usize
  let s := index_mut_back a3
  check.ring.add_pairs_loop lamWordInst { start := i2, «end» := b } room1 left
    right m both s b

/-- [seed_engine::check::ring::totals]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.totals_loop0_loop0.body
  {W : Type} (lamWordInst : lam.Word W)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) (b : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some n =>
    let i ← m * b
    let i1 ← i + n
    let a ← Slice.index_usize sums i1
    let a1 ← lam.eight.total lamWordInst a
    let i2 ← m * b
    let i3 ← i2 + n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) out i3
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::totals]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.totals_loop0_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) (b : Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) (m : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.totals_loop0_loop0.body lamWordInst sums b
      m iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::totals]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.totals_loop0.body
  {W : Type} (lamWordInst : lam.Word W)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let out1 ←
      check.ring.totals_loop0_loop0 lamWordInst { start := m, «end» := b } sums
        b out m
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::totals]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.totals_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) (b : Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.totals_loop0.body lamWordInst sums b iter1
      out1)
    (iter, out)

/-- [seed_engine::check::ring::totals]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.totals
  {W : Type} (lamWordInst : lam.Word W)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let a ← lam.zero lamWordInst
  let i ← b * b
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a i
  check.ring.totals_loop0 lamWordInst { start := 0#usize, «end» := b } sums b
    out

/-- [seed_engine::check::ring::pairs]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.pairs_loop0_loop0.body
  {W : Type} (lamWordInst : lam.Word W)
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (room : lam.eight.Room W)
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 512#usize)) × (lam.eight.Room W) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize))) ((alloc.vec.Vec (Array
    (lam.eight.Lanes W) 512#usize)) × (lam.eight.Room W) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, room, both))
  | some m =>
    let s := alloc.vec.Vec.deref left
    let s1 := alloc.vec.Vec.deref right
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut both)
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sums)
    let (room1, s4, s5) ← check.ring.add_pairs lamWordInst room s s1 m s2 s3
    let sums1 := deref_mut_back1 s5
    let both1 := deref_mut_back s4
    ok (cont (iter1, sums1, room1, both1))

/-- [seed_engine::check::ring::pairs]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.pairs_loop0_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (room : lam.eight.Room W)
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (lam.eight.Room W) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, sums1, room1, both1) => check.ring.pairs_loop0_loop0.body
      lamWordInst left right iter1 sums1 room1 both1)
    (iter, sums, room, both)

/-- [seed_engine::check::ring::pairs]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.pairs_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) (b : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (room : lam.eight.Room W)
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 512#usize)) × (lam.eight.Room W) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize))) ((alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, left, right, both))
  | some run1 =>
    let i ← 8#usize * run1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut left)
    let s1 ← check.ring.all_places lamWordInst x size i s
    let i1 ← 8#usize * run1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut right)
    let s3 ← check.ring.all_places lamWordInst y size i1 s2
    let right1 := deref_mut_back1 s3
    let left1 := deref_mut_back s1
    let (sums1, room1, both1) ←
      check.ring.pairs_loop0_loop0 lamWordInst { start := 0#usize, «end» := b }
        sums room left1 right1 both
    ok (cont (iter1, sums1, room1, left1, right1, both1))

/-- [seed_engine::check::ring::pairs]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.pairs_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array W 256#usize)) (y : Slice (Array W 256#usize))
  (b : Std.Usize) (size : Std.Usize)
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (room : lam.eight.Room W)
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, sums1, room1, left1, right1, both1) =>
      check.ring.pairs_loop0.body lamWordInst x y b size iter1 sums1 room1
      left1 right1 both1)
    (iter, sums, room, left, right, both)

/-- [seed_engine::check::ring::pairs]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.pairs
  {W : Type} (lamWordInst : lam.Word W) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let i := Slice.len x
  let size ← core.num.Usize.div_ceil i b
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      lamWordInst.coredefaultDefaultInst
  let a := Array.repeat 512#usize l
  let i1 ← b * b
  let sums ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a i1
  let room ← lam.eight.Room.new lamWordInst
  let a1 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let left ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a1 b
  let a2 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let right ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a2 b
  let a3 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let both ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a3 2#usize
  let i2 ← core.num.Usize.div_ceil size 8#usize
  let (sums1, left1, right1, both1) ←
    check.ring.pairs_loop0 lamWordInst { start := 0#usize, «end» := i2 } x y b
      size sums room left right both
  let s := alloc.vec.Vec.deref sums1
  let out ← check.ring.totals lamWordInst s b
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      512#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) sums1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) left1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) right1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) both1
  ok out

/-- [seed_engine::check::ring::spread_all]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.spread_all_loop.body
  {W : Type} (lamWordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize))) (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let a1 ← Slice.index_usize a m
    let a2 ← lam.eight.spread lamWordInst a1
    let out1 ← alloc.vec.Vec.push out a2
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::spread_all]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.spread_all_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Slice (Array W 256#usize))
  (out : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.spread_all_loop.body lamWordInst a iter1
      out1)
    (iter, out)

/-- [seed_engine::check::ring::spread_all]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.spread_all
  {W : Type} (lamWordInst : lam.Word W) (a : Slice (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  := do
  let i := Slice.len a
  let out :=
    alloc.vec.Vec.with_capacity (Array (lam.eight.Lanes W) 256#usize) i
  let i1 := Slice.len a
  check.ring.spread_all_loop lamWordInst { start := 0#usize, «end» := i1 } a
    out

/-- [seed_engine::check::ring::mix_places]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.mix_places_loop.body
  {W : Type} (lamWordInst : lam.Word W) (v : Slice (Array W 256#usize))
  (size : Std.Usize) («at» : Std.Usize)
  (weights : Slice (Array (lam.eight.Lanes W) 256#usize))
  (iter : core.ops.range.Range Std.Usize) (room : lam.eight.Room W)
  (sum : Array (lam.eight.Lanes W) 512#usize)
  (part : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (Array (lam.eight.Lanes W) 512#usize) × (Slice (Array (lam.eight.Lanes W)
    256#usize))) ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 512#usize) ×
    (Slice (Array (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, sum, part))
  | some m =>
    let (a, index_mut_back) ← Slice.index_mut_usize part 1#usize
    let a1 ← check.ring.places lamWordInst v size m «at» a
    let part1 := index_mut_back a1
    let a2 ← Slice.index_usize part1 1#usize
    let a3 ← Slice.index_usize part1 0#usize
    let a4 ←
      lam.minus (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) a2 a3
    let part2 ← Slice.update part1 1#usize a4
    let a5 ← Slice.index_usize weights m
    let a6 ← Slice.index_usize part2 1#usize
    let (room1, sum1) ← lam.eight.Room.add lamWordInst room sum a5 a6
    ok (cont (iter1, room1, sum1, part2))

/-- [seed_engine::check::ring::mix_places]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.mix_places_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (room : lam.eight.Room W) (v : Slice (Array W 256#usize)) (size : Std.Usize)
  («at» : Std.Usize) (weights : Slice (Array (lam.eight.Lanes W) 256#usize))
  (sum : Array (lam.eight.Lanes W) 512#usize)
  (part : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 512#usize) × (Slice
    (Array (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, room1, sum1, part1) => check.ring.mix_places_loop.body
      lamWordInst v size «at» weights iter1 room1 sum1 part1)
    (iter, room, sum, part)

/-- [seed_engine::check::ring::mix_places]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.mix_places
  {W : Type} (lamWordInst : lam.Word W) (room : lam.eight.Room W)
  (v : Slice (Array W 256#usize)) (p : (Std.Usize × Std.Usize))
  (weights : Slice (Array (lam.eight.Lanes W) 256#usize))
  (sum : Array (lam.eight.Lanes W) 512#usize)
  (part : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 512#usize) × (Slice
    (Array (lam.eight.Lanes W) 256#usize)))
  := do
  let (size, «at») := p
  let (a, index_mut_back) ← Slice.index_mut_usize part 0#usize
  let a1 ← check.ring.places lamWordInst v size 0#usize «at» a
  let (s, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice (lam.eight.Lanes W))) sum
      { «end» := 256#usize }
  let part1 := index_mut_back a1
  let a2 ← Slice.index_usize part1 0#usize
  let s1 ← lift (Array.to_slice a2)
  let s2 ←
    core.slice.Slice.copy_from_slice (lam.eight.Lanes.Insts.CoreMarkerCopy
      lamWordInst.coremarkerCopyInst) s s1
  let sum1 := index_mut_back1 s2
  let (s3, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice (lam.eight.Lanes W)))
      sum1 { start := 256#usize }
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      lamWordInst.coredefaultDefaultInst
  let s4 ←
    core.slice.Slice.fill (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst) s3 l
  let i := Slice.len weights
  let sum2 := index_mut_back2 s4
  let (room1, sum3, part2) ←
    check.ring.mix_places_loop lamWordInst { start := 1#usize, «end» := i }
      room v size «at» weights sum2 part1
  let a3 ←
    lam.reduce (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) sum3
  let part3 ← Slice.update part2 0#usize a3
  ok (room1, sum3, part3)

/-- [seed_engine::check::ring::take_places]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.take_places_loop.body
  {W : Type} (lamWordInst : lam.Word W)
  (part : Array (lam.eight.Lanes W) 256#usize)
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← lam.eight.take lamWordInst part i
    let s ← Slice.update v i a
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::take_places]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.take_places_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : Slice (Array W 256#usize)) (part : Array (lam.eight.Lanes W) 256#usize)
  :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, v1) => check.ring.take_places_loop.body lamWordInst part iter1
      v1)
    (iter, v)

/-- [seed_engine::check::ring::take_places]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.take_places
  {W : Type} (lamWordInst : lam.Word W) (v : Slice (Array W 256#usize))
  («at» : Std.Usize) («end» : Std.Usize)
  (part : Array (lam.eight.Lanes W) 256#usize) :
  Result (Slice (Array W 256#usize))
  := do
  check.ring.take_places_loop lamWordInst { start := «at», «end» } v part

/-- [seed_engine::check::ring::mix]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.mix_loop.body
  {W : Type} (lamWordInst : lam.Word W) (size : Std.Usize)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array W 256#usize))
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (part : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (room : lam.eight.Room W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (lam.eight.Room W))
    ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, sum, part))
  | some run1 =>
    let s := alloc.vec.Vec.deref v
    let i ← 8#usize * run1
    let s1 := alloc.vec.Vec.deref weights
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 512#usize)) sum 0#usize
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut part)
    let (room1, a1, s3) ←
      check.ring.mix_places lamWordInst room s (size, i) s1 a s2
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i1 ← 8#usize * run1
    let i2 ← run1 + 1#usize
    let i3 ← 8#usize * i2
    let i4 ← check.ring.least size i3
    let part1 := deref_mut_back s3
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 256#usize)) part1 0#usize
    let s5 ← check.ring.take_places lamWordInst s4 i1 i4 a2
    let v1 := deref_mut_back1 s5
    let sum1 := index_mut_back a1
    ok (cont (iter1, v1, sum1, part1, room1))

/-- [seed_engine::check::ring::mix]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.mix_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array W 256#usize)) (size : Std.Usize)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (part : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (room : lam.eight.Room W) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize)))
  := do
  loop
    (fun (iter1, v1, sum1, part1, room1) => check.ring.mix_loop.body
      lamWordInst size weights iter1 v1 sum1 part1 room1)
    (iter, v, sum, part, room)

/-- [seed_engine::check::ring::mix]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.mix
  {W : Type} (lamWordInst : lam.Word W) (v : alloc.vec.Vec (Array W 256#usize))
  («at» : Slice (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let i := alloc.vec.Vec.len v
  let i1 := Slice.len «at»
  let size ← core.num.Usize.div_ceil i i1
  let weights ← check.ring.spread_all lamWordInst «at»
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      lamWordInst.coredefaultDefaultInst
  let a := Array.repeat 512#usize l
  let sum ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a 1#usize
  let a1 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let part ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a1 2#usize
  let room ← lam.eight.Room.new lamWordInst
  let i2 ← core.num.Usize.div_ceil size 8#usize
  let (v1, sum1, part1) ←
    check.ring.mix_loop lamWordInst { start := 0#usize, «end» := i2 } v size
      weights sum part room
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      512#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) sum1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) part1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      (Array W 256#usize)) v1 { start := size }
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ←
    Slice.Insts.ZeroizeZeroize.zeroize lamWordInst.zeroizeDefaultIsZeroesInst
      s1
  let s3 := as_flattened_mut_back s2
  let v2 := index_mut_back s3
  alloc.vec.Vec.truncate Global v2 size

/-- [seed_engine::check::ring::factor]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.factor
  {W : Type} (lamWordInst : lam.Word W) (ring : program.Ring) (n : Std.Usize) :
  Result W
  := do
  match ring with
  | program.Ring.Bit => lamWordInst.of 1#u64
  | program.Ring.Residue => lamWordInst.of 1#u64
  | program.Ring.K => lamWordInst.of 1#u64
  | program.Ring.F => lamWordInst.of 1#u64
  | program.Ring.Z low =>
    let i ← n - low
    let i1 ← 1#u64 <<< i
    lamWordInst.of i1
  | program.Ring.L _ => lamWordInst.of 1#u64
  | program.Ring.P => lamWordInst.of 1#u64
  | program.Ring.Six => lamWordInst.of 1#u64
  | program.Ring.Short => lamWordInst.of 1#u64
  | program.Ring.P26 => lamWordInst.of 1#u64
  | program.Ring.Large => lamWordInst.of 1#u64
  | program.Ring.Large6 => lamWordInst.of 1#u64

/-- [seed_engine::check::ring::drawn]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.drawn
  {W : Type} (lamWordInst : lam.Word W) (coins : mldsa.keccak.Stream)
  (n : Std.Usize) (without : Std.U64) (of : Std.U64) :
  Result ((Array W 256#usize) × mldsa.keccak.Stream)
  := do
  let (l, coins1) ← lam.Lam.draw coins n
  let s ← lift (Array.to_slice l)
  let out ← lam.read lamWordInst s
  let i ← rule.ROW_WEIGHTS
  let i1 ← lift (i ||| of)
  let b ← rule.off without i1
  if b
  then
    let i2 ← lift (without &&& of)
    let i3 ← lift (UScalar.cast_fromBool .Usize (i2 = 0#u64))
    let out1 ← check.ring.node lamWordInst i3
    ok (out1, coins1)
  else ok (out, coins1)

/-- [seed_engine::check::ring::weigh_line]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.weigh_line_loop.body
  {W : Type} (lamWordInst : lam.Word W) (i : Std.U64) (n : Std.Usize)
  (without : Std.U64) (factor : W) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (weights : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array W 256#usize))) (mldsa.keccak.Stream × (alloc.vec.Vec
    (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, weights))
  | some _ =>
    let weight ← lam.zero lamWordInst
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut weight)
    let (a, coins1) ← check.ring.drawn lamWordInst coins n without i
    let s1 ← lam.add_scaled lamWordInst s a factor
    let weight1 := to_slice_mut_back s1
    let weights1 ← alloc.vec.Vec.push weights weight1
    ok (cont (iter1, coins1, weights1))

/-- [seed_engine::check::ring::weigh_line]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.weigh_line_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.U64) (n : Std.Usize) (coins : mldsa.keccak.Stream)
  (without : Std.U64) (weights : alloc.vec.Vec (Array W 256#usize))
  (factor : W) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (Array W 256#usize)))
  := do
  loop
    (fun (iter1, coins1, weights1) => check.ring.weigh_line_loop.body
      lamWordInst i n without factor iter1 coins1 weights1)
    (iter, coins, weights)

/-- [seed_engine::check::ring::weigh_line]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.weigh_line
  {W : Type} (lamWordInst : lam.Word W) (line : program.Line) (n : Std.Usize)
  (coins : mldsa.keccak.Stream) (without : Std.U64)
  (weights : alloc.vec.Vec (Array W 256#usize)) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (Array W 256#usize)))
  := do
  let factor ← check.ring.factor lamWordInst line.ring n
  let i ← core.num.Usize.div_ceil line.count 256#usize
  check.ring.weigh_line_loop lamWordInst { start := 0#usize, «end» := i }
    line.rule n coins without weights factor

/-- [seed_engine::check::ring::weights]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.weights_loop.body
  {W : Type} (lamWordInst : lam.Word W) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (n : Std.Usize) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (weights : alloc.vec.Vec (Array W 256#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec Std.Usize))
    (mldsa.keccak.Stream × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec
    Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, weights, starts))
  | some i =>
    let i1 := alloc.vec.Vec.len weights
    let starts1 ← alloc.vec.Vec.push starts i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i2
    let (coins1, weights1) ←
      check.ring.weigh_line lamWordInst l n coins without weights
    ok (cont (iter1, coins1, weights1, starts1))

/-- [seed_engine::check::ring::weights]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.weights_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize) (n : Std.Usize)
  (coins : mldsa.keccak.Stream) (without : Std.U64)
  (weights : alloc.vec.Vec (Array W 256#usize))
  (starts : alloc.vec.Vec Std.Usize) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec (Array W 256#usize)) ×
    (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, coins1, weights1, starts1) => check.ring.weights_loop.body
      lamWordInst plan v n without iter1 coins1 weights1 starts1)
    (iter, coins, weights, starts)

/-- [seed_engine::check::ring::weights]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.weights
  {W : Type} (lamWordInst : lam.Word W) (plan : program.Plan)
  (folds : program.Folds) (n : Std.Usize) (coins : mldsa.keccak.Stream)
  (without : Std.U64) :
  Result (((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec Std.Usize)) ×
    mldsa.keccak.Stream)
  := do
  let i := alloc.vec.Vec.len folds.small
  let (coins1, weights, starts) ←
    check.ring.weights_loop lamWordInst { start := 0#usize, «end» := i } plan
      folds.small n coins without (alloc.vec.Vec.new (Array W 256#usize))
      (alloc.vec.Vec.new Std.Usize)
  ok ((weights, starts), coins1)

/-- [seed_engine::check::ring::sums]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.sums_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (e : small.Small)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (check.ring.Sums W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (check.ring.Sums W))) (small.Small × (alloc.vec.Vec (check.ring.Sums W))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (e, sums))
  | some _ =>
    let s ← check.ring.Sums.new lamWordInst e.m
    let sums1 ← alloc.vec.Vec.push sums s
    ok (cont (iter1, sums1))

/-- [seed_engine::check::ring::sums]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.sums_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (e : small.Small) (sums : alloc.vec.Vec (check.ring.Sums W)) :
  Result (small.Small × (alloc.vec.Vec (check.ring.Sums W)))
  := do
  loop
    (fun (iter1, sums1) => check.ring.sums_loop0.body lamWordInst e iter1
      sums1)
    (iter, sums)

/-- [seed_engine::check::ring::sums]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.sums_loop1.body
  {W : Type} (lamWordInst : lam.Word W) (v : alloc.vec.Vec program.Line)
  (v1 : alloc.vec.Vec Std.Usize) (b : Bool) (store1 : store.Store)
  (weights : Slice (Array W 256#usize)) (starts : Slice Std.Usize)
  (e : small.Small) (all : Bool) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (check.ring.Sums W)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (check.ring.Sums W))) (alloc.vec.Vec (check.ring.Sums W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        v i1
    let i2 ← Slice.index_usize starts i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array W 256#usize))
        weights { start := i2 }
    let (line1, i3) ←
      if b
      then ok (line, 0#usize)
      else
        do
        let i4 ← lift (core.option.Option.unwrap_or line.slot 0#usize)
        ok (line, i4)
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (check.ring.Sums W)) sums i3
    let s2 ← check.ring.rows lamWordInst e store1 line1 s all s1
    let sums1 := index_mut_back s2
    ok (cont (iter1, sums1))

/-- [seed_engine::check::ring::sums]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.sums_loop1
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec program.Line) (v1 : alloc.vec.Vec Std.Usize) (b : Bool)
  (store1 : store.Store) (weights : Slice (Array W 256#usize))
  (starts : Slice Std.Usize) (e : small.Small) (all : Bool)
  (sums : alloc.vec.Vec (check.ring.Sums W)) :
  Result (alloc.vec.Vec (check.ring.Sums W))
  := do
  loop
    (fun (iter1, sums1) => check.ring.sums_loop1.body lamWordInst v v1 b store1
      weights starts e all iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::ring::sums]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.sums
  {W : Type} (lamWordInst : lam.Word W) (plan : program.Plan)
  (folds : program.Folds) (store1 : store.Store)
  (weights : Slice (Array W 256#usize)) (starts : Slice Std.Usize) :
  Result (alloc.vec.Vec (check.ring.Sums W))
  := do
  let e ← keys.Terms.small plan.terms
  let all ← alloc.vec.Vec.is_empty Global folds.blocks
  let i := alloc.vec.Vec.len folds.further
  let i1 ← 1#usize + i
  let (e1, sums) ←
    check.ring.sums_loop0 lamWordInst { start := 0#usize, «end» := i1 } e
      (alloc.vec.Vec.new (check.ring.Sums W))
  let i2 := alloc.vec.Vec.len folds.small
  check.ring.sums_loop1 lamWordInst { start := 0#usize, «end» := i2 }
    plan.lines folds.small folds.alone store1 weights starts e1 all sums

/-- [seed_engine::check::add_entries]: loop body 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_entries_loop0_loop0.body
  (start : Std.Usize) (left : program.Wire) (right : program.Wire)
  (iter : core.ops.range.Range Std.Usize) (entries : alloc.vec.Vec check.Entry)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Entry)) (alloc.vec.Vec check.Entry))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some group =>
    let i ← start + group
    let entries1 ←
      alloc.vec.Vec.push entries ({ left, right, group, weight := i } :
        check.Entry)
    ok (cont (iter1, entries1))

/-- [seed_engine::check::add_entries]: loop 1:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_entries_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (start : Std.Usize)
  (entries : alloc.vec.Vec check.Entry) (left : program.Wire)
  (right : program.Wire) :
  Result (alloc.vec.Vec check.Entry)
  := do
  loop
    (fun (iter1, entries1) => check.add_entries_loop0_loop0.body start left
      right iter1 entries1)
    (iter, entries)

/-- [seed_engine::check::add_entries]: loop body 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.add_entries_loop0.body
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (groups : Std.Usize)
  (start : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (entries : alloc.vec.Vec check.Entry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Entry)) (alloc.vec.Vec check.Entry))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entries)
  | some t =>
    let (left, right) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (program.Wire
        × program.Wire)) v t
    let entries1 ←
      check.add_entries_loop0_loop0 { start := 0#usize, «end» := groups } start
        entries left right
    ok (cont (iter1, entries1))

/-- [seed_engine::check::add_entries]: loop 0:
    Source: 'seed-engine/src/check.rs' -/
@[rust_loop]
def _root_.seed_engine.check.add_entries_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (groups : Std.Usize)
  (start : Std.Usize) (entries : alloc.vec.Vec check.Entry) :
  Result (alloc.vec.Vec check.Entry)
  := do
  loop
    (fun (iter1, entries1) => check.add_entries_loop0.body v groups start iter1
      entries1)
    (iter, entries)

/-- [seed_engine::check::add_entries]:
    Source: 'seed-engine/src/check.rs' -/
def _root_.seed_engine.check.add_entries
  (line : program.Line) (groups : Std.Usize) (start : Std.Usize)
  (entries : alloc.vec.Vec check.Entry) :
  Result (alloc.vec.Vec check.Entry)
  := do
  let i := alloc.vec.Vec.len line.form.products
  check.add_entries_loop0 { start := 0#usize, «end» := i } line.form.products
    groups start entries

/-- [seed_engine::check::ring::entries]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.entries_loop.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (starts : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec check.Entry) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.Entry)) (alloc.vec.Vec check.Entry))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let line ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    let i2 ← core.num.Usize.div_ceil line.count 256#usize
    let i3 ← Slice.index_usize starts i
    let out1 ← check.add_entries line i2 i3 out
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::entries]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.entries_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (starts : Slice Std.Usize)
  (out : alloc.vec.Vec check.Entry) :
  Result (alloc.vec.Vec check.Entry)
  := do
  loop
    (fun (iter1, out1) => check.ring.entries_loop.body plan v starts iter1
      out1)
    (iter, out)

/-- [seed_engine::check::ring::entries]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.entries
  (plan : program.Plan) (folds : program.Folds) (starts : Slice Std.Usize) :
  Result (alloc.vec.Vec check.Entry)
  := do
  let b ← alloc.vec.Vec.is_empty Global folds.blocks
  let i ← lift (UScalar.cast_fromBool .Usize (¬ b))
  let i1 := alloc.vec.Vec.len folds.small
  let i2 ← i * i1
  check.ring.entries_loop { start := 0#usize, «end» := i2 } plan folds.small
    starts (alloc.vec.Vec.new check.Entry)

/-- [seed_engine::check::ring::star_entries]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.star_entries_loop.body
  (plan : program.Plan) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    match l.form.star with
    | none => ok (cont (iter1, out))
    | some p =>
      let (_, s) := p
      let i2 ← program.Plan.count plan s
      let out1 ← out + i2
      ok (cont (iter1, out1))

/-- [seed_engine::check::ring::star_entries]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.star_entries_loop
  (iter : core.ops.range.Range Std.Usize) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => check.ring.star_entries_loop.body plan v iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::star_entries]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.star_entries
  (plan : program.Plan) (folds : program.Folds) : Result Std.Usize := do
  let i := alloc.vec.Vec.len folds.small
  check.ring.star_entries_loop { start := 0#usize, «end» := i } plan
    folds.small 0#usize

/-- [seed_engine::check::ring::further]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.further_loop.body
  {W : Type} (lamWordInst : lam.Word W) (powers : Slice (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice (check.ring.Sums W))
  (room : lam.eight.Room W) (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (check.ring.Sums W)) × (lam.eight.Room W) × (alloc.vec.Vec (Array W
    256#usize))) ((alloc.vec.Vec (Array W 256#usize)) × (Slice (check.ring.Sums
    W)) × (lam.eight.Room W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, sums, room))
  | some s =>
    let (s1, index_mut_back) ← Slice.index_mut_usize sums s
    let (a, s2, room1) ← check.ring.Sums.total lamWordInst s1 room powers
    let out1 ← alloc.vec.Vec.push out a
    let s3 := index_mut_back s2
    ok (cont (iter1, s3, room1, out1))

/-- [seed_engine::check::ring::further]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.further_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (check.ring.Sums W)) (room : lam.eight.Room W)
  (powers : Slice (Array W 256#usize))
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (Slice (check.ring.Sums W)) ×
    (lam.eight.Room W))
  := do
  loop
    (fun (iter1, sums1, room1, out1) => check.ring.further_loop.body
      lamWordInst powers iter1 sums1 room1 out1)
    (iter, sums, room, out)

/-- [seed_engine::check::ring::further]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.further
  {W : Type} (lamWordInst : lam.Word W) (sums : Slice (check.ring.Sums W))
  (room : lam.eight.Room W) (powers : Slice (Array W 256#usize)) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (Slice (check.ring.Sums W)) ×
    (lam.eight.Room W))
  := do
  let i := Slice.len sums
  let i1 ← i - 1#usize
  let out := alloc.vec.Vec.with_capacity (Array W 256#usize) i1
  let i2 := Slice.len sums
  check.ring.further_loop lamWordInst { start := 1#usize, «end» := i2 } sums
    room powers out

/-- [seed_engine::check::ring::width]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.width (ring : program.Ring) : Result Std.Usize := do
  match ring with
  | program.Ring.Bit => ok 0#usize
  | program.Ring.Residue => ok 0#usize
  | program.Ring.K => ok 0#usize
  | program.Ring.F => ok 0#usize
  | program.Ring.Z _ => ok 0#usize
  | program.Ring.L n => ok n
  | program.Ring.P => ok 0#usize
  | program.Ring.Six => ok 0#usize
  | program.Ring.Short => ok 0#usize
  | program.Ring.P26 => ok 0#usize
  | program.Ring.Large => ok 0#usize
  | program.Ring.Large6 => ok 0#usize

/-- [seed_engine::check::ring::last]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.last
  {W : Type} (lamWordInst : lam.Word W) (store1 : store.Store)
  (mask : program.Wire) (without : Std.U64) :
  Result (Array W 256#usize)
  := do
  let i ← rule.LAST_MASK
  let b ← rule.off without i
  if b
  then lam.zero lamWordInst
  else
    let d ← store.Store.point store1 mask
    let s ← store.Data.l d
    let l ← Slice.index_usize s 0#usize
    let s1 ← lift (Array.to_slice l)
    lam.read lamWordInst s1

/-- [seed_engine::check::ring::first_turn]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.first_turn_loop.body
  {W : Type} (lamWordInst : lam.Word W) (spread : Slice (lam.Spread W))
  (x : Slice Std.U64) (m : Std.Usize) (run1 : Std.Usize) (l : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : lam.Sum W)
  (plane : lam.Spread W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.Sum W) ×
    (lam.Spread W)) ((lam.Sum W) × (lam.Spread W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, plane))
  | some i =>
    let i1 ← i % m
    let i2 ← i1 * count
    let i3 ← i / m
    let i4 ← run1 * i3
    let i5 ← i2 + i4
    let i6 ← 256#usize * l
    let i7 ← i5 + i6
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) x
        { start := i7 }
    let a ← lam.read lamWordInst s
    let plane1 ← lam.Spread.set lamWordInst plane a
    let s1 ← Slice.index_usize spread i
    let sum1 ← lam.Sum.add lamWordInst sum s1 plane1
    ok (cont (iter1, sum1, plane1))

/-- [seed_engine::check::ring::first_turn]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.first_turn_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (spread : Slice (lam.Spread W)) (x : Slice Std.U64) (m : Std.Usize)
  (run1 : Std.Usize) (l : Std.Usize) (sum : lam.Sum W) (plane : lam.Spread W)
  (count : Std.Usize) :
  Result ((lam.Sum W) × (lam.Spread W))
  := do
  loop
    (fun (iter1, sum1, plane1) => check.ring.first_turn_loop.body lamWordInst
      spread x m run1 l count iter1 sum1 plane1)
    (iter, sum, plane)

/-- [seed_engine::check::ring::first_turn]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.first_turn
  {W : Type} (lamWordInst : lam.Word W) (spread : Slice (lam.Spread W))
  (x : Slice Std.U64) (t : (Std.Usize × Std.Usize × Std.Usize))
  (sum : lam.Sum W) (plane : lam.Spread W) :
  Result ((Array W 256#usize) × (lam.Sum W) × (lam.Spread W))
  := do
  let (m, run1, l) := t
  let i := Slice.len x
  let count ← i / m
  let sum1 ← lam.Sum.Insts.CoreDefaultDefault.default lamWordInst
  let i1 := Slice.len spread
  let (sum2, plane1) ←
    check.ring.first_turn_loop lamWordInst { start := 0#usize, «end» := i1 }
      spread x m run1 l sum1 plane count
  let a ← lam.Sum.reduce lamWordInst sum2
  ok (a, sum2, plane1)

/-- [seed_engine::check::ring::lanes]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.lanes_loop.body
  {W : Type} (lamWordInst : lam.Word W) (x : Slice Std.U64) (m : Std.Usize)
  (run1 : Std.Usize) (b : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← i % m
    let i2 ← i1 * count
    let i3 ← i / m
    let i4 ← run1 * i3
    let i5 ← i2 + i4
    let i6 ← i5 + b
    let i7 ← Slice.index_usize x i6
    let t ← lamWordInst.of i7
    let s ← Slice.update values i t
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::lanes]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.lanes_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (x : Slice Std.U64) (m : Std.Usize) (run1 : Std.Usize) (b : Std.Usize)
  (values : Slice W) (count : Std.Usize) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, values1) => check.ring.lanes_loop.body lamWordInst x m run1 b
      count iter1 values1)
    (iter, values)

/-- [seed_engine::check::ring::lanes]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.lanes
  {W : Type} (lamWordInst : lam.Word W) (x : Slice Std.U64) (m : Std.Usize)
  (run1 : Std.Usize) (b : Std.Usize) (values : Slice W) :
  Result (Slice W)
  := do
  let i := Slice.len x
  let count ← i / m
  let i1 := Slice.len values
  check.ring.lanes_loop lamWordInst { start := 0#usize, «end» := i1 } x m run1
    b values count

/-- [seed_engine::check::ring::weigh_powers]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.weigh_powers_loop.body
  {W : Type} (lamWordInst : lam.Word W)
  (weights : Slice (Array (lam.eight.Lanes W) 256#usize))
  (powers : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : lam.eight.Room W)
  (sum : Array (lam.eight.Lanes W) 512#usize)
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (Array (lam.eight.Lanes W) 512#usize) × (Slice (Array (lam.eight.Lanes W)
    256#usize))) ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 512#usize) ×
    (Slice (Array (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, sum, factors))
  | some j =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut sum)
    let l ←
      lam.eight.Lanes.Insts.CoreDefaultDefault.default
        lamWordInst.coredefaultDefaultInst
    let s1 ←
      core.slice.Slice.fill (lam.eight.Lanes.Insts.CoreCloneClone
        lamWordInst.coremarkerCopyInst.cloneInst) s l
    let sum1 := to_slice_mut_back s1
    let i ← j / m
    let a ← Slice.index_usize weights i
    let i1 ← j % m
    let a1 ← Slice.index_usize powers i1
    let (room1, sum2) ← lam.eight.Room.add lamWordInst room sum1 a a1
    let a2 ←
      lam.reduce (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) sum2
    let s2 ← Slice.update factors j a2
    ok (cont (iter1, room1, sum2, s2))

/-- [seed_engine::check::ring::weigh_powers]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.weigh_powers_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (room : lam.eight.Room W)
  (weights : Slice (Array (lam.eight.Lanes W) 256#usize))
  (powers : Slice (Array (lam.eight.Lanes W) 256#usize))
  (sum : Array (lam.eight.Lanes W) 512#usize)
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) (m : Std.Usize) :
  Result ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 512#usize) × (Slice
    (Array (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, room1, sum1, factors1) => check.ring.weigh_powers_loop.body
      lamWordInst weights powers m iter1 room1 sum1 factors1)
    (iter, room, sum, factors)

/-- [seed_engine::check::ring::weigh_powers]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.weigh_powers
  {W : Type} (lamWordInst : lam.Word W) (room : lam.eight.Room W)
  (weights : Slice (Array (lam.eight.Lanes W) 256#usize))
  (powers : Slice (Array (lam.eight.Lanes W) 256#usize))
  (sum : Array (lam.eight.Lanes W) 512#usize)
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 512#usize) × (Slice
    (Array (lam.eight.Lanes W) 256#usize)))
  := do
  let m := Slice.len powers
  let i ← 8#usize * m
  check.ring.weigh_powers_loop lamWordInst { start := 0#usize, «end» := i }
    room weights powers sum factors m

/-- [seed_engine::check::ring::one_or_both]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.one_or_both
  {W : Type} (lamWordInst : lam.Word W)
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) (a : Std.Usize)
  (b : Std.Usize) (both : Bool) («to» : Array (lam.eight.Lanes W) 256#usize) :
  Result (Array (lam.eight.Lanes W) 256#usize)
  := do
  let to1 ← Slice.index_usize factors a
  if both
  then
    let a1 ← Slice.index_usize factors b
    lam.plus (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) to1 a1
  else ok to1

/-- [seed_engine::check::ring::add_row]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_row_loop.body
  {W : Type} (lamWordInst : lam.Word W)
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize))
  (row : Slice (Array (lam.eight.Lanes W) 256#usize)) (k1 : Std.Usize)
  (other : Std.Usize) (twice : Bool) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (room : lam.eight.Room W)
  (both : Array (lam.eight.Lanes W) 256#usize)
  (sum : Array (lam.eight.Lanes W) 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (Array (lam.eight.Lanes W) 256#usize) × (Array (lam.eight.Lanes W)
    512#usize)) ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 256#usize) ×
    (Array (lam.eight.Lanes W) 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, both, sum))
  | some c =>
    let i ← m * k1
    let i1 ← i + c
    let i2 ← m * other
    let i3 ← i2 + c
    let both1 ← check.ring.one_or_both lamWordInst factors i1 i3 twice both
    let a ← Slice.index_usize row c
    let (room1, sum1) ← lam.eight.Room.add lamWordInst room sum both1 a
    ok (cont (iter1, room1, both1, sum1))

/-- [seed_engine::check::ring::add_row]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_row_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (room : lam.eight.Room W)
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize))
  (row : Slice (Array (lam.eight.Lanes W) 256#usize)) (k1 : Std.Usize)
  (other : Std.Usize) (twice : Bool)
  (both : Array (lam.eight.Lanes W) 256#usize)
  (sum : Array (lam.eight.Lanes W) 512#usize) (m : Std.Usize) :
  Result ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 256#usize) × (Array
    (lam.eight.Lanes W) 512#usize))
  := do
  loop
    (fun (iter1, room1, both1, sum1) => check.ring.add_row_loop.body
      lamWordInst factors row k1 other twice m iter1 room1 both1 sum1)
    (iter, room, both, sum)

/-- [seed_engine::check::ring::add_row]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.add_row
  {W : Type} (lamWordInst : lam.Word W) (room : lam.eight.Room W)
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize))
  (row : Slice (Array (lam.eight.Lanes W) 256#usize))
  (t : (Std.Usize × Std.Usize × Bool))
  (both : Array (lam.eight.Lanes W) 256#usize)
  (sum : Array (lam.eight.Lanes W) 512#usize) :
  Result ((lam.eight.Room W) × (Array (lam.eight.Lanes W) 256#usize) × (Array
    (lam.eight.Lanes W) 512#usize))
  := do
  let (k1, other, twice) := t
  let m := Slice.len row
  check.ring.add_row_loop lamWordInst { start := 0#usize, «end» := m } room
    factors row k1 other twice both sum m

/-- [seed_engine::check::ring::product]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.product
  {W : Type} (lamWordInst : lam.Word W) (e : small.Small)
  (x : Slice (Array (lam.eight.Lanes W) 256#usize))
  (y : Slice (Array (lam.eight.Lanes W) 256#usize))
  (row : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (Slice (Array (lam.eight.Lanes W) 256#usize))
  := do
  let a ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let row1 ←
    core.slice.Slice.fill (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) row a
  let row2 ←
    lam.add_products (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
      row1 x y
  lam.lower (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst) e row2

/-- [seed_engine::check::ring::add_blocks]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_blocks_loop0_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (m : Std.Usize) (i : Std.U8)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize))
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool)
  (k1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (room : lam.eight.Room W)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize))
  (row : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (Slice (Array (lam.eight.Lanes W) 512#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize))) ((lam.eight.Room W) × (Slice (Array (lam.eight.Lanes W)
    512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, sums, row, both))
  | some other =>
    let i1 ← m * k1
    let i2 ← k1 + 1#usize
    let i3 ← m * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array (lam.eight.Lanes W) 256#usize)) left
        { start := i1, «end» := i3 }
    let i4 ← m * other
    let i5 ← other + 1#usize
    let i6 ← m * i5
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array (lam.eight.Lanes W) 256#usize)) right
        { start := i4, «end» := i6 }
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let s3 ← check.ring.product lamWordInst { m, low := i } s s1 s2
    let row1 := deref_mut_back s3
    let s4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        (lam.eight.Lanes W) 256#usize)) row1 { «end» := m }
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 256#usize)) both 0#usize
    let i7 ← 8#usize * k1
    let i8 ← i7 + other
    let (a1, index_mut_back1) ← Slice.index_mut_usize sums i8
    let (room1, a2, a3) ←
      check.ring.add_row lamWordInst room factors s4 (k1, other, squares &&
        (other > k1)) a a1
    let both1 := index_mut_back a2
    let s5 := index_mut_back1 a3
    ok (cont (iter1, room1, s5, row1, both1))

/-- [seed_engine::check::ring::add_blocks]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_blocks_loop0_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (i : Std.U8) (room : lam.eight.Room W)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize))
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize))
  (row : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) (k1 : Std.Usize)
  :
  Result ((lam.eight.Room W) × (Slice (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, room1, sums1, row1, both1) =>
      check.ring.add_blocks_loop0_loop0.body lamWordInst m i left right factors
      squares k1 iter1 room1 sums1 row1 both1)
    (iter, room, sums, row, both)

/-- [seed_engine::check::ring::add_blocks]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.add_blocks_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (m : Std.Usize) (i : Std.U8)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize))
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool)
  (iter : core.ops.range.Range Std.Usize) (room : lam.eight.Room W)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize))
  (row : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (Slice (Array (lam.eight.Lanes W) 512#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize))) ((lam.eight.Room W) × (Slice (Array (lam.eight.Lanes W)
    512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, sums, row))
  | some k1 =>
    let i1 ← lift (UScalar.cast_fromBool .Usize squares)
    let i2 ← i1 * k1
    let (room1, sums1, row1, both1) ←
      check.ring.add_blocks_loop0_loop0 lamWordInst
        { start := i2, «end» := 8#usize } m i room left right factors squares
        sums row both k1
    ok (cont (iter1, room1, sums1, row1, both1))

/-- [seed_engine::check::ring::add_blocks]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.add_blocks_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (m : Std.Usize) (i : Std.U8) (room : lam.eight.Room W)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize))
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize))
  (row : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (both : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((lam.eight.Room W) × (Slice (Array (lam.eight.Lanes W) 512#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, room1, sums1, row1, both1) => check.ring.add_blocks_loop0.body
      lamWordInst m i left right factors squares iter1 room1 sums1 row1 both1)
    (iter, room, sums, row, both)

/-- [seed_engine::check::ring::add_blocks]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.add_blocks
  {W : Type} (lamWordInst : lam.Word W) (e : small.Small)
  (room : lam.eight.Room W)
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize))
  (factors : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool)
  (sums : Slice (Array (lam.eight.Lanes W) 512#usize)) :
  Result ((lam.eight.Room W) × (Slice (Array (lam.eight.Lanes W) 512#usize)))
  := do
  let a ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let i ← 2#usize * e.m
  let i1 ← i - 1#usize
  let row ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a i1
  let a1 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let both ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a1 1#usize
  let (room1, sums1, row1) ←
    check.ring.add_blocks_loop0 lamWordInst
      { start := 0#usize, «end» := 8#usize } e.m e.low room left right factors
      squares sums row both
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) row1
  ok (room1, sums1)

/-- [seed_engine::check::ring::put_all]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.put_all_loop.body
  {W : Type} (lamWordInst : lam.Word W) (lane : Std.Usize)
  (a : Slice (Array W 256#usize)) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    (lam.eight.Lanes W) 256#usize))) (Slice (Array (lam.eight.Lanes W)
    256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some j =>
    let (a1, index_mut_back) ← Slice.index_mut_usize «to» j
    let a2 ← Slice.index_usize a j
    let a3 ← lam.eight.put lamWordInst a1 lane a2
    let s := index_mut_back a3
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::put_all]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.put_all_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) (lane : Std.Usize)
  (a : Slice (Array W 256#usize)) :
  Result (Slice (Array (lam.eight.Lanes W) 256#usize))
  := do
  loop
    (fun (iter1, to1) => check.ring.put_all_loop.body lamWordInst lane a iter1
      to1)
    (iter, «to»)

/-- [seed_engine::check::ring::put_all]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.put_all
  {W : Type} (lamWordInst : lam.Word W)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) (lane : Std.Usize)
  (a : Slice (Array W 256#usize)) :
  Result (Slice (Array (lam.eight.Lanes W) 256#usize))
  := do
  let i := Slice.len a
  check.ring.put_all_loop lamWordInst { start := 0#usize, «end» := i } «to»
    lane a

/-- [seed_engine::check::ring::by_powers]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.by_powers_loop.body
  {W : Type} (lamWordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (powers : Slice (Array W 256#usize)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← j / m
    let a1 ← Slice.index_usize a i
    let i1 ← j % m
    let a2 ← Slice.index_usize powers i1
    let a3 ← lam.times lamWordInst a1 a2
    let out1 ← alloc.vec.Vec.push out a3
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::by_powers]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.by_powers_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Slice (Array W 256#usize)) (powers : Slice (Array W 256#usize))
  (m : Std.Usize) (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.by_powers_loop.body lamWordInst a powers m
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::by_powers]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.by_powers
  {W : Type} (lamWordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (powers : Slice (Array W 256#usize)) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let m := Slice.len powers
  let i ← count * m
  check.ring.by_powers_loop lamWordInst { start := 0#usize, «end» := i } a
    powers m (alloc.vec.Vec.new (Array W 256#usize))

/-- [seed_engine::check::ring::cut_all]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.cut_all_loop.body
  {W : Type} (lamWordInst : lam.Word W) (a : Slice (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec (lam.Spread W))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (lam.Spread W))) (alloc.vec.Vec (lam.Spread W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a1 ← Slice.index_usize a i
    let s ← lam.Spread.of lamWordInst a1
    let out1 ← alloc.vec.Vec.push out s
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::cut_all]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.cut_all_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (a : Slice (Array W 256#usize)) (out : alloc.vec.Vec (lam.Spread W)) :
  Result (alloc.vec.Vec (lam.Spread W))
  := do
  loop
    (fun (iter1, out1) => check.ring.cut_all_loop.body lamWordInst a iter1
      out1)
    (iter, out)

/-- [seed_engine::check::ring::cut_all]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.cut_all
  {W : Type} (lamWordInst : lam.Word W) (a : Slice (Array W 256#usize)) :
  Result (alloc.vec.Vec (lam.Spread W))
  := do
  let i := Slice.len a
  check.ring.cut_all_loop lamWordInst { start := 0#usize, «end» := i } a
    (alloc.vec.Vec.new (lam.Spread W))

/-- [seed_engine::check::ring::column]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.column_loop.body
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (store1 : store.Store) (m : Std.Usize) (i : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize)) × (Slice (Array W 256#usize))) ((Slice (Array W 256#usize)) ×
    (Slice (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some k1 =>
    let i1 ← k1 * size
    let i2 ← i1 + i
    let entry ← Slice.index_usize entries i2
    let d ← store.Store.point store1 entry.left
    let s ← store.Data.wide d
    let i3 ← m * k1
    let i4 ← k1 + 1#usize
    let i5 ← m * i4
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array W 256#usize)) x
        { start := i3, «end» := i5 }
    let s2 ← lam.planes lamWordInst s entry.group s1
    let d1 ← store.Store.point store1 entry.right
    let s3 ← store.Data.wide d1
    let i6 ← m * k1
    let i7 ← k1 + 1#usize
    let i8 ← m * i7
    let (s4, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice (Array W 256#usize)) y
        { start := i6, «end» := i8 }
    let s5 ← lam.planes lamWordInst s3 entry.group s4
    let y1 := index_mut_back1 s5
    let x1 := index_mut_back s2
    ok (cont (iter1, x1, y1))

/-- [seed_engine::check::ring::column]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.column_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (entries : Slice check.Entry) (store1 : store.Store) (m : Std.Usize)
  (i : Std.Usize) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize)) (size : Std.Usize) :
  Result ((Slice (Array W 256#usize)) × (Slice (Array W 256#usize)))
  := do
  loop
    (fun (iter1, x1, y1) => check.ring.column_loop.body lamWordInst entries
      store1 m i size iter1 x1 y1)
    (iter, x, y)

/-- [seed_engine::check::ring::column]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.column
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (store1 : store.Store) (p : (Std.Usize × Std.Usize))
  (x : Slice (Array W 256#usize)) (y : Slice (Array W 256#usize)) :
  Result (Std.Usize × (Slice (Array W 256#usize)) × (Slice (Array W
    256#usize)))
  := do
  let (m, i) := p
  let i1 := Slice.len entries
  let size ← core.num.Usize.div_ceil i1 8#usize
  let i2 := Slice.len entries
  let i3 ← i2 - i
  let here ← core.num.Usize.div_ceil i3 size
  let (x1, y1) ←
    check.ring.column_loop lamWordInst { start := 0#usize, «end» := here }
      entries store1 m i x y size
  ok (here, x1, y1)

/-- [seed_engine::check::ring::columns]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.columns_loop.body
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (store1 : store.Store) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array W 256#usize))
  (y : Slice (Array W 256#usize))
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize)) × (Slice (Array W 256#usize)) × (Slice (Array (lam.eight.Lanes
    W) 256#usize)) × (Slice (Array (lam.eight.Lanes W) 256#usize))) ((Slice
    (Array W 256#usize)) × (Slice (Array W 256#usize)) × (Slice (Array
    (lam.eight.Lanes W) 256#usize)) × (Slice (Array (lam.eight.Lanes W)
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, left, right))
  | some i =>
    let (here, x1, y1) ←
      check.ring.column lamWordInst entries store1 (m, i) x y
    let i1 ← m * here
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array W 256#usize)) x1
        { start := i1 }
    let a ← lam.zero lamWordInst
    let s1 ←
      core.slice.Slice.fill (core.clone.CloneArray 256#usize
        lamWordInst.coremarkerCopyInst.cloneInst) s a
    let i2 ← m * here
    let (s2, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice (Array W 256#usize)) y1
        { start := i2 }
    let a1 ← lam.zero lamWordInst
    let s3 ←
      core.slice.Slice.fill (core.clone.CloneArray 256#usize
        lamWordInst.coremarkerCopyInst.cloneInst) s2 a1
    let x2 := index_mut_back s1
    let left1 ← check.ring.put_all lamWordInst left i x2
    let y2 := index_mut_back1 s3
    let right1 ← check.ring.put_all lamWordInst right i y2
    ok (cont (iter1, x2, y2, left1, right1))

/-- [seed_engine::check::ring::columns]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.columns_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (entries : Slice check.Entry) (store1 : store.Store) (m : Std.Usize)
  (x : Slice (Array W 256#usize)) (y : Slice (Array W 256#usize))
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((Slice (Array W 256#usize)) × (Slice (Array W 256#usize)) × (Slice
    (Array (lam.eight.Lanes W) 256#usize)) × (Slice (Array (lam.eight.Lanes W)
    256#usize)))
  := do
  loop
    (fun (iter1, x1, y1, left1, right1) => check.ring.columns_loop.body
      lamWordInst entries store1 m iter1 x1 y1 left1 right1)
    (iter, x, y, left, right)

/-- [seed_engine::check::ring::columns]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.columns
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (store1 : store.Store) (p : (Std.Usize × Std.Usize))
  (x : Slice (Array W 256#usize)) (y : Slice (Array W 256#usize))
  (left : Slice (Array (lam.eight.Lanes W) 256#usize))
  (right : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result ((Slice (Array W 256#usize)) × (Slice (Array W 256#usize)) × (Slice
    (Array (lam.eight.Lanes W) 256#usize)) × (Slice (Array (lam.eight.Lanes W)
    256#usize)))
  := do
  let (m, run1) := p
  let i ← 8#usize * run1
  let i1 := Slice.len entries
  let i2 ← core.num.Usize.div_ceil i1 8#usize
  let i3 ← run1 + 1#usize
  let i4 ← 8#usize * i3
  let i5 ← check.ring.least i2 i4
  check.ring.columns_loop lamWordInst { start := i, «end» := i5 } entries
    store1 m x y left right

/-- [seed_engine::check::ring::weigh_place]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.weigh_place_loop.body
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (weights : Slice (Array W 256#usize)) (i : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    (lam.eight.Lanes W) 256#usize)) × Bool) (Bool × (Slice (Array
    (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (squares, «to»))
  | some k1 =>
    let i1 ← k1 * size
    let i2 ← i1 + i
    let entry ← Slice.index_usize entries i2
    let b ← program.Wire.Insts.CoreCmpPartialEqWire.eq entry.left entry.right
    let (a, index_mut_back) ← Slice.index_mut_usize «to» k1
    let a1 ← Slice.index_usize weights entry.weight
    let a2 ← lam.eight.put lamWordInst a i a1
    let s := index_mut_back a2
    ok (cont (iter1, s, squares && b))

/-- [seed_engine::check::ring::weigh_place]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.weigh_place_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (entries : Slice check.Entry) (weights : Slice (Array W 256#usize))
  (i : Std.Usize) («to» : Slice (Array (lam.eight.Lanes W) 256#usize))
  (size : Std.Usize) (squares : Bool) :
  Result (Bool × (Slice (Array (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, to1, squares1) => check.ring.weigh_place_loop.body lamWordInst
      entries weights i size iter1 to1 squares1)
    (iter, «to», squares)

/-- [seed_engine::check::ring::weigh_place]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.weigh_place
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (weights : Slice (Array W 256#usize)) (i : Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (Bool × (Slice (Array (lam.eight.Lanes W) 256#usize)))
  := do
  let i1 := Slice.len entries
  let size ← core.num.Usize.div_ceil i1 8#usize
  let i2 := Slice.len entries
  let i3 ← i2 - i
  let i4 ← core.num.Usize.div_ceil i3 size
  check.ring.weigh_place_loop lamWordInst { start := 0#usize, «end» := i4 }
    entries weights i «to» size true

/-- [seed_engine::check::ring::weigh_run]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.weigh_run_loop.body
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (weights : Slice (Array W 256#usize)) (iter : core.ops.range.Range Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array
    (lam.eight.Lanes W) 256#usize)) × Bool) (Bool × (Slice (Array
    (lam.eight.Lanes W) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (squares, «to»))
  | some i =>
    let (b, to1) ← check.ring.weigh_place lamWordInst entries weights i «to»
    ok (cont (iter1, to1, squares && b))

/-- [seed_engine::check::ring::weigh_run]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.weigh_run_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (entries : Slice check.Entry) (weights : Slice (Array W 256#usize))
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) (squares : Bool) :
  Result (Bool × (Slice (Array (lam.eight.Lanes W) 256#usize)))
  := do
  loop
    (fun (iter1, to1, squares1) => check.ring.weigh_run_loop.body lamWordInst
      entries weights iter1 to1 squares1)
    (iter, «to», squares)

/-- [seed_engine::check::ring::weigh_run]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.weigh_run
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (weights : Slice (Array W 256#usize)) (run1 : Std.Usize)
  («to» : Slice (Array (lam.eight.Lanes W) 256#usize)) :
  Result (Bool × (Slice (Array (lam.eight.Lanes W) 256#usize)))
  := do
  let a ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let to1 ←
    core.slice.Slice.fill (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) «to» a
  let i ← 8#usize * run1
  let i1 := Slice.len entries
  let i2 ← core.num.Usize.div_ceil i1 8#usize
  let i3 ← run1 + 1#usize
  let i4 ← 8#usize * i3
  let i5 ← check.ring.least i2 i4
  check.ring.weigh_run_loop lamWordInst { start := i, «end» := i5 } entries
    weights to1 true

/-- [seed_engine::check::ring::weigh]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.weigh_loop.body
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (weights : Slice (Array W 256#usize)) (plain : Slice (Array W 256#usize))
  (m : Std.Usize) (i : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize plain j
    let i1 ← j / m
    let i2 ← i1 * size
    let i3 ← i2 + i
    let e ← Slice.index_usize entries i3
    let a1 ← Slice.index_usize weights e.weight
    let a2 ← lam.times lamWordInst a a1
    let s ← Slice.update out j a2
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::weigh]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.weigh_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (entries : Slice check.Entry) (weights : Slice (Array W 256#usize))
  (plain : Slice (Array W 256#usize)) (m : Std.Usize) (i : Std.Usize)
  (out : Slice (Array W 256#usize)) (size : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.weigh_loop.body lamWordInst entries
      weights plain m i size iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::weigh]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.weigh
  {W : Type} (lamWordInst : lam.Word W) (entries : Slice check.Entry)
  (weights : Slice (Array W 256#usize)) (plain : Slice (Array W 256#usize))
  (p : (Std.Usize × Std.Usize)) (out : Slice (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  let (m, i) := p
  let i1 := Slice.len entries
  let size ← core.num.Usize.div_ceil i1 8#usize
  let i2 := Slice.len out
  check.ring.weigh_loop lamWordInst { start := 0#usize, «end» := i2 } entries
    weights plain m i out size

/-- [seed_engine::check::ring::join]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.join_loop0_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (sums : Slice (Array W 256#usize))
  (b : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some k1 =>
    let i ← m * b
    let i1 ← i + k1
    let a ← Slice.index_usize sums i1
    let i2 ← m * b
    let i3 ← i2 + m
    let a1 ← Slice.index_usize sums i3
    let a2 ← lam.minus lamWordInst a a1
    let i4 ← k1 * b
    let i5 ← i4 + k1
    let a3 ← Slice.index_usize sums i5
    let pair ← lam.minus lamWordInst a2 a3
    let i6 ← m * b
    let i7 ← i6 + k1
    let a4 ← Slice.index_usize p i7
    let a5 ← lam.plus lamWordInst a4 pair
    let i8 ← m * b
    let i9 ← i8 + k1
    let s ← Slice.update p i9 a5
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::join]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.join_loop0_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (p : Slice (Array W 256#usize)) (sums : Slice (Array W 256#usize))
  (b : Std.Usize) (m : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, p1) => check.ring.join_loop0_loop0.body lamWordInst sums b m
      iter1 p1)
    (iter, p)

/-- [seed_engine::check::ring::join]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.join_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (sums : Slice (Array W 256#usize))
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (p : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some m =>
    let i ← m * b
    let i1 ← i + m
    let a ← Slice.index_usize p i1
    let i2 ← m * b
    let i3 ← i2 + m
    let a1 ← Slice.index_usize sums i3
    let a2 ← lam.plus lamWordInst a a1
    let i4 ← m * b
    let i5 ← i4 + m
    let s ← Slice.update p i5 a2
    let i6 ← m + 1#usize
    let p1 ←
      check.ring.join_loop0_loop0 lamWordInst { start := i6, «end» := b } s
        sums b m
    ok (cont (iter1, p1))

/-- [seed_engine::check::ring::join]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.join_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (p : Slice (Array W 256#usize)) (sums : Slice (Array W 256#usize))
  (b : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, p1) => check.ring.join_loop0.body lamWordInst sums b iter1 p1)
    (iter, p)

/-- [seed_engine::check::ring::join]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.join
  {W : Type} (lamWordInst : lam.Word W) (p : Slice (Array W 256#usize))
  (sums : Slice (Array W 256#usize)) (b : Std.Usize) :
  Result (Slice (Array W 256#usize))
  := do
  check.ring.join_loop0 lamWordInst { start := 0#usize, «end» := b } p sums b

/-- [seed_engine::check::ring::at_node]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.at_node_loop.body
  {W : Type} (lamWordInst : lam.Word W) (p : Slice (Array W 256#usize))
  (b : Std.Usize) («at» : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (inner : Slice (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array W
    256#usize))) (Slice (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inner)
  | some m =>
    let s := alloc.vec.Vec.deref «at»
    let i ← m * b
    let i1 ← m + 1#usize
    let i2 ← i1 * b
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array W 256#usize)) p { start := i, «end» := i2 }
    let a ← lam.dot lamWordInst s s1
    let s2 ← Slice.update inner m a
    ok (cont (iter1, s2))

/-- [seed_engine::check::ring::at_node]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.at_node_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (p : Slice (Array W 256#usize)) (inner : Slice (Array W 256#usize))
  (b : Std.Usize) («at» : alloc.vec.Vec (Array W 256#usize)) :
  Result (Slice (Array W 256#usize))
  := do
  loop
    (fun (iter1, inner1) => check.ring.at_node_loop.body lamWordInst p b «at»
      iter1 inner1)
    (iter, inner)

/-- [seed_engine::check::ring::at_node]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.at_node
  {W : Type} (lamWordInst : lam.Word W) (under : Slice (Array W 256#usize))
  (p : Slice (Array W 256#usize)) («at» : Std.Usize)
  (inner : Slice (Array W 256#usize)) :
  Result ((Array W 256#usize) × (Slice (Array W 256#usize)))
  := do
  let b := Slice.len under
  let a ← check.ring.node lamWordInst «at»
  let at1 ← check.ring.basis lamWordInst under a
  let inner1 ←
    check.ring.at_node_loop lamWordInst { start := 0#usize, «end» := b } p
      inner b at1
  let s := alloc.vec.Vec.deref at1
  let a1 ← lam.dot lamWordInst s inner1
  ok (a1, inner1)

/-- [seed_engine::check::ring::coefficients]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.coefficients_loop.body
  {W : Type} (x : Slice (Array W 256#usize)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : Slice W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W)) (Slice W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some j =>
    let a1 ← Slice.index_usize x j
    let t ← Array.index_usize a1 a
    let s ← Slice.update values j t
    ok (cont (iter1, s))

/-- [seed_engine::check::ring::coefficients]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.coefficients_loop
  {W : Type} (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array W 256#usize)) (a : Std.Usize) (values : Slice W) :
  Result (Slice W)
  := do
  loop
    (fun (iter1, values1) => check.ring.coefficients_loop.body x a iter1
      values1)
    (iter, values)

/-- [seed_engine::check::ring::coefficients]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.coefficients
  {W : Type} (lamWordInst : lam.Word W) (x : Slice (Array W 256#usize))
  (a : Std.Usize) (values : Slice W) :
  Result (Slice W)
  := do
  let i := Slice.len values
  check.ring.coefficients_loop { start := 0#usize, «end» := i } x a values

/-- [seed_engine::check::ring::lefts]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.lefts_loop.body
  {W : Type} (lamWordInst : lam.Word W) (x : Slice (Array W 256#usize))
  (weighed : Slice (Array W 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (values : Slice W) (wide : Array W 512#usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W) × (Array W
    512#usize) × (alloc.vec.Vec (Array W 256#usize))) ((Slice W) × (Array W
    512#usize) × (alloc.vec.Vec (Array W 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, wide, out))
  | some a =>
    let values1 ← check.ring.coefficients lamWordInst x a values
    let t ← lamWordInst.coredefaultDefaultInst.default
    let wide1 := Array.repeat 512#usize t
    let i ← a + 256#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice W)) wide1
        { start := a, «end» := i }
    let a1 ← lam.combine lamWordInst weighed values1
    let s1 ← lift (Array.to_slice a1)
    let s2 ←
      core.slice.Slice.copy_from_slice lamWordInst.coremarkerCopyInst s s1
    let wide2 := index_mut_back s2
    let a2 ← lam.reduce lamWordInst wide2
    let out1 ← alloc.vec.Vec.push out a2
    ok (cont (iter1, values1, wide2, out1))

/-- [seed_engine::check::ring::lefts]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.lefts_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (Array W 256#usize)) (weighed : Slice (Array W 256#usize))
  (values : Slice W) (wide : Array W 512#usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result ((Slice W) × (Array W 512#usize) × (alloc.vec.Vec (Array W
    256#usize)))
  := do
  loop
    (fun (iter1, values1, wide1, out1) => check.ring.lefts_loop.body
      lamWordInst x weighed iter1 values1 wide1 out1)
    (iter, values, wide, out)

/-- [seed_engine::check::ring::lefts]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.lefts
  {W : Type} (lamWordInst : lam.Word W) (x : Slice (Array W 256#usize))
  (weighed : Slice (Array W 256#usize)) (values : Slice W)
  (wide : Array W 512#usize) (out : alloc.vec.Vec (Array W 256#usize)) :
  Result ((Slice W) × (Array W 512#usize) × (alloc.vec.Vec (Array W
    256#usize)))
  := do
  check.ring.lefts_loop lamWordInst { start := 0#usize, «end» := 256#usize } x
    weighed values wide out

/-- [seed_engine::check::ring::rights]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.rights_loop.body
  {W : Type} (lamWordInst : lam.Word W) (y : Slice (Array W 256#usize))
  (plain : Slice (Array W 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (values : Slice W) (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice W) ×
    (alloc.vec.Vec (Array W 256#usize))) ((Slice W) × (alloc.vec.Vec (Array W
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (values, out))
  | some a =>
    let values1 ← check.ring.coefficients lamWordInst y a values
    let a1 ← lam.combine lamWordInst plain values1
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, values1, out1))

/-- [seed_engine::check::ring::rights]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.rights_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (y : Slice (Array W 256#usize)) (plain : Slice (Array W 256#usize))
  (values : Slice W) (out : alloc.vec.Vec (Array W 256#usize)) :
  Result ((Slice W) × (alloc.vec.Vec (Array W 256#usize)))
  := do
  loop
    (fun (iter1, values1, out1) => check.ring.rights_loop.body lamWordInst y
      plain iter1 values1 out1)
    (iter, values, out)

/-- [seed_engine::check::ring::rights]:
    Source: 'seed-engine/src/check/ring.rs' -/
@[reducible]
def _root_.seed_engine.check.ring.rights
  {W : Type} (lamWordInst : lam.Word W) (y : Slice (Array W 256#usize))
  (plain : Slice (Array W 256#usize)) (values : Slice W)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result ((Slice W) × (alloc.vec.Vec (Array W 256#usize)))
  := do
  check.ring.rights_loop lamWordInst { start := 0#usize, «end» := 256#usize } y
    plain values out

/-- [seed_engine::check::ring::at_coin]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.at_coin_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (kept : Slice lam.Lam)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let i ← m - 1#usize
    let l ← Slice.index_usize kept i
    let s ← lift (Array.to_slice l)
    let a ← lam.read lamWordInst s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) all m
    let all1 := index_mut_back a
    ok (cont (iter1, all1))

/-- [seed_engine::check::ring::at_coin]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.at_coin_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice lam.Lam) (all : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, all1) => check.ring.at_coin_loop0.body lamWordInst kept iter1
      all1)
    (iter, all)

/-- [seed_engine::check::ring::at_coin]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.at_coin_loop1.body
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some m =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) all 0#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) all m
    let a2 ← lam.minus lamWordInst a a1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) all 0#usize
    let all1 := index_mut_back a2
    ok (cont (iter1, all1))

/-- [seed_engine::check::ring::at_coin]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.at_coin_loop1
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, all1) => check.ring.at_coin_loop1.body lamWordInst iter1 all1)
    (iter, all)

/-- [seed_engine::check::ring::at_coin]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.at_coin
  {W : Type} (lamWordInst : lam.Word W) (z : Array W 256#usize)
  (kept : Slice lam.Lam) (far : Slice (Array W 256#usize)) :
  Result (Array W 256#usize)
  := do
  let i := Slice.len far
  let all ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) z i
  let i1 := Slice.len far
  let all1 ←
    check.ring.at_coin_loop0 lamWordInst { start := 1#usize, «end» := i1 } kept
      all
  let i2 := Slice.len kept
  let i3 ← i2 / 2#usize
  let i4 ← i3 + 1#usize
  let all2 ←
    check.ring.at_coin_loop1 lamWordInst { start := 1#usize, «end» := i4 } all1
  let s := alloc.vec.Vec.deref all2
  let out ← lam.dot lamWordInst far s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) all2
  ok out

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::turn]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.turn
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (factors : Slice (Array W 256#usize)) (x : Slice Std.U64) (s : Slice Std.U64)
  (b : Std.Usize) (turn : Array W 256#usize) (values : Slice W) :
  Result ((check.ring.Side W) × (Array W 256#usize) × (Slice W))
  := do
  let i := Slice.len s
  let run1 ← i / self.e.m
  let values1 ← check.ring.lanes lamWordInst x self.e.m run1 b values
  let lane ← lam.combine lamWordInst factors values1
  let (s1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeToUsizeSlice W) values1
      { «end» := self.e.m }
  let s2 ← check.ring.lanes lamWordInst s self.e.m run1 b s1
  let s3 := alloc.vec.Vec.deref self.powers
  let values2 := index_mut_back s2
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      W) values2 { «end» := self.e.m }
  let point ← lam.combine lamWordInst s3 s4
  let v ← alloc.vec.Vec.push self.x turn
  let v1 ← alloc.vec.Vec.push self.y point
  let turn1 ← check.ring.next lamWordInst turn lane
  ok ({ self with x := v, y := v1 }, turn1, values2)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::star]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.star_loop0_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (x : Slice Std.U64) (s : Slice Std.U64)
  (factors : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (self : check.ring.Side W)
  (turn : Array W 256#usize) (values : alloc.vec.Vec W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.ring.Side W) ×
    (Array W 256#usize) × (alloc.vec.Vec W)) ((check.ring.Side W) × (Array W
    256#usize) × (alloc.vec.Vec W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, turn, values))
  | some b =>
    let s1 := alloc.vec.Vec.deref factors
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
    let (self1, turn1, s3) ←
      check.ring.Side.turn lamWordInst self s1 x s b turn s2
    let values1 := deref_mut_back s3
    ok (cont (iter1, self1, turn1, values1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::star]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.star_loop0_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : check.ring.Side W) (x : Slice Std.U64) (s : Slice Std.U64)
  (factors : alloc.vec.Vec (Array W 256#usize)) (turn : Array W 256#usize)
  (values : alloc.vec.Vec W) :
  Result ((check.ring.Side W) × (Array W 256#usize) × (alloc.vec.Vec W))
  := do
  loop
    (fun (iter1, self1, turn1, values1) =>
      check.ring.Side.star_loop0_loop0.body lamWordInst x s factors iter1 self1
      turn1 values1)
    (iter, self, turn, values)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::star]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.star_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (m : Std.Usize) (x : Slice Std.U64)
  (s : Slice Std.U64) (run1 : Std.Usize)
  (factors : alloc.vec.Vec (Array W 256#usize))
  (spread : alloc.vec.Vec (lam.Spread W))
  (iter : core.ops.range.Range Std.Usize) (self : check.ring.Side W)
  (sum : lam.Sum W) (plane : lam.Spread W) (turn : Array W 256#usize)
  (values : alloc.vec.Vec W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.ring.Side W) ×
    (lam.Sum W) × (lam.Spread W) × (Array W 256#usize) × (alloc.vec.Vec W))
    ((check.ring.Side W) × (lam.Sum W) × (lam.Spread W) × (Array W 256#usize) ×
    (alloc.vec.Vec W)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum, plane, turn, values))
  | some l =>
    let s1 := alloc.vec.Vec.deref spread
    let (turn1, sum1, plane1) ←
      check.ring.first_turn lamWordInst s1 x (m, run1, l) sum plane
    let i ← 256#usize * l
    let i1 ← l + 1#usize
    let i2 ← 256#usize * i1
    let (self1, turn2, values1) ←
      check.ring.Side.star_loop0_loop0 lamWordInst { start := i, «end» := i2 }
        self x s factors turn1 values
    ok (cont (iter1, self1, sum1, plane1, turn2, values1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::star]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.star_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : check.ring.Side W) (m : Std.Usize) (x : Slice Std.U64)
  (s : Slice Std.U64) (run1 : Std.Usize)
  (factors : alloc.vec.Vec (Array W 256#usize))
  (spread : alloc.vec.Vec (lam.Spread W)) (sum : lam.Sum W)
  (plane : lam.Spread W) (turn : Array W 256#usize) (values : alloc.vec.Vec W)
  :
  Result ((check.ring.Side W) × (lam.Sum W) × (lam.Spread W) × (Array W
    256#usize) × (alloc.vec.Vec W))
  := do
  loop
    (fun (iter1, self1, sum1, plane1, turn1, values1) =>
      check.ring.Side.star_loop0.body lamWordInst m x s run1 factors spread
      iter1 self1 sum1 plane1 turn1 values1)
    (iter, self, sum, plane, turn, values)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::star]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.star
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (store1 : store.Store) (p : (program.Wire × program.Wire))
  (first : Std.Usize) :
  Result (check.ring.Side W)
  := do
  let (left, right) := p
  let d ← store.Store.point store1 left
  let x ← store.Data.wide d
  let d1 ← store.Store.point store1 right
  let s ← store.Data.wide d1
  let i := Slice.len s
  let run1 ← i / self.e.m
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Array
      W 256#usize)) self.weights { start := first }
  let s2 := alloc.vec.Vec.deref self.powers
  let i1 := Slice.len x
  let i2 ← i1 / self.e.m
  let i3 ← i2 / run1
  let factors ← check.ring.by_powers lamWordInst s1 s2 i3
  let s3 := alloc.vec.Vec.deref factors
  let spread ← check.ring.cut_all lamWordInst s3
  let sum ← lam.Sum.Insts.CoreDefaultDefault.default lamWordInst
  let plane ← lam.Spread.Insts.CoreDefaultDefault.default lamWordInst
  let turn ← lam.zero lamWordInst
  let t ← lamWordInst.coredefaultDefaultInst.default
  let i4 := alloc.vec.Vec.len factors
  let values ←
    alloc.vec.from_elem lamWordInst.coremarkerCopyInst.cloneInst t i4
  let i5 ← run1 / 256#usize
  let (self1, sum1, plane1, turn1, values1) ←
    check.ring.Side.star_loop0 lamWordInst { start := 0#usize, «end» := i5 }
      self self.e.m x s run1 factors spread sum plane turn values
  let _ ←
    zeroize.Zeroize.Blanket.zeroize (lam.Sum.Insts.ZeroizeDefaultIsZeroes
      lamWordInst) sum1
  let _ ←
    zeroize.Zeroize.Blanket.zeroize (lam.Spread.Insts.ZeroizeDefaultIsZeroes
      lamWordInst) plane1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst) turn1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst) values1
  ok self1

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::stars]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.stars_loop.body
  {W : Type} (lamWordInst : lam.Word W) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (starts : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : check.ring.Side W) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.ring.Side W))
    (check.ring.Side W))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Line)
        plan.lines i1
    match l.form.star with
    | none => ok (cont (iter1, self))
    | some star =>
      let i2 ← Slice.index_usize starts i
      let self1 ← check.ring.Side.star lamWordInst self store1 star i2
      ok (cont (iter1, self1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::stars]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.stars_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (self : check.ring.Side W) (plan : program.Plan)
  (v : alloc.vec.Vec Std.Usize) (store1 : store.Store)
  (starts : Slice Std.Usize) :
  Result (check.ring.Side W)
  := do
  loop
    (fun (iter1, self1) => check.ring.Side.stars_loop.body lamWordInst plan v
      store1 starts iter1 self1)
    (iter, self)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::stars]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.stars
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store)
  (starts : Slice Std.Usize) :
  Result (check.ring.Side W)
  := do
  let i := alloc.vec.Vec.len folds.small
  check.ring.Side.stars_loop lamWordInst { start := 0#usize, «end» := i } self
    plan folds.small store1 starts

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::batch]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.batch
  {W : Type} (lamWordInst : lam.Word W) (plan : program.Plan)
  (folds : program.Folds) (store1 : store.Store) (coins : mldsa.keccak.Stream)
  (without : Std.U64) :
  Result ((check.ring.Side W) × mldsa.keccak.Stream)
  := do
  let e ← keys.Terms.small plan.terms
  let n ← check.ring.width folds.ring
  let ((weights, starts), coins1) ←
    check.ring.weights lamWordInst plan folds n coins without
  let powers ← lam.powers lamWordInst e n
  let s := alloc.vec.Vec.deref weights
  let s1 := alloc.vec.Vec.deref starts
  let sums ← check.ring.sums lamWordInst plan folds store1 s s1
  let s2 := alloc.vec.Vec.deref starts
  let entries ← check.ring.entries plan folds s2
  let stars ← check.ring.star_entries plan folds
  let room ← lam.eight.Room.new lamWordInst
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
  let s4 := alloc.vec.Vec.deref powers
  let (others, s5, room1) ← check.ring.further lamWordInst s3 room s4
  let a ← lam.zero lamWordInst
  let sums1 := deref_mut_back s5
  let (s6, _) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (check.ring.Sums W)) sums1 0#usize
  let s7 := alloc.vec.Vec.deref powers
  let (a1, _, _) ← check.ring.Sums.total lamWordInst s6 room1 s7
  let z ← lam.minus lamWordInst a a1
  let i ← stars + 1#usize
  let x := alloc.vec.Vec.with_capacity (Array W 256#usize) i
  let i1 ← stars + 1#usize
  let y := alloc.vec.Vec.with_capacity (Array W 256#usize) i1
  match folds.last with
  | none => ok ({ n, e, powers, weights, entries, x, y, z, others }, coins1)
  | some p =>
    let (mask, _) := p
    let s8 := alloc.vec.Vec.deref starts
    let side ←
      check.ring.Side.stars lamWordInst
        { n, e, powers, weights, entries, x, y, z, others } plan folds store1
        s8
    let a2 ← check.ring.last lamWordInst store1 mask without
    let v ← alloc.vec.Vec.push side.x a2
    let a3 ← lam.zero lamWordInst
    let v1 ← alloc.vec.Vec.push side.y a3
    ok ({ side with x := v, y := v1 }, coins1)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::cross]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.cross_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (m : Std.Usize) (i : Std.U8) (v : alloc.vec.Vec (Array W 256#usize))
  (v1 : alloc.vec.Vec check.Entry) (store1 : store.Store)
  (powers : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (iter : core.ops.range.Range Std.Usize) (room : lam.eight.Room W)
  (x : alloc.vec.Vec (Array W 256#usize))
  (y : alloc.vec.Vec (Array W 256#usize))
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (factors : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room W) ×
    (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W)
    256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)))
    ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize))
    × (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec (Array
    (lam.eight.Lanes W) 512#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y, left, right, sums))
  | some run1 =>
    let s := alloc.vec.Vec.deref v1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut y)
    let (s3, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut left)
    let (s4, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut right)
    let (s5, s6, s7, s8) ←
      check.ring.columns lamWordInst s store1 (self.e.m, run1) s1 s2 s3 s4
    let s9 := alloc.vec.Vec.deref v1
    let s10 := alloc.vec.Vec.deref v
    let (s11, deref_mut_back4) ← lift (alloc.vec.Vec.deref_mut weights)
    let (squares, s12) ← check.ring.weigh_run lamWordInst s9 s10 run1 s11
    let weights1 := deref_mut_back4 s12
    let s13 := alloc.vec.Vec.deref weights1
    let s14 := alloc.vec.Vec.deref powers
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 512#usize)) sums 64#usize
    let (s15, deref_mut_back5) ← lift (alloc.vec.Vec.deref_mut factors)
    let (room1, a1, s16) ←
      check.ring.weigh_powers lamWordInst room s13 s14 a s15
    let left1 := deref_mut_back2 s7
    let s17 := alloc.vec.Vec.deref left1
    let right1 := deref_mut_back3 s8
    let s18 := alloc.vec.Vec.deref right1
    let factors1 := deref_mut_back5 s16
    let s19 := alloc.vec.Vec.deref factors1
    let sums1 := index_mut_back a1
    let (s20, deref_mut_back6) ← lift (alloc.vec.Vec.deref_mut sums1)
    let (room2, s21) ←
      check.ring.add_blocks lamWordInst { m, low := i } room1 s17 s18 s19
        squares s20
    let sums2 := deref_mut_back6 s21
    let y1 := deref_mut_back1 s6
    let x1 := deref_mut_back s5
    ok (cont (iter1, room2, x1, y1, left1, right1, weights1, factors1, sums2))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::cross]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.cross_loop0
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (i : Std.U8)
  (v : alloc.vec.Vec (Array W 256#usize)) (v1 : alloc.vec.Vec check.Entry)
  (store1 : store.Store) (room : lam.eight.Room W)
  (x : alloc.vec.Vec (Array W 256#usize))
  (y : alloc.vec.Vec (Array W 256#usize))
  (left : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (right : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (factors : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (powers : alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize))
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize)) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W
    256#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes W) 256#usize)) × (alloc.vec.Vec
    (Array (lam.eight.Lanes W) 512#usize)))
  := do
  loop
    (fun (iter1, room1, x1, y1, left1, right1, weights1, factors1, sums1) =>
      check.ring.Side.cross_loop0.body lamWordInst self m i v v1 store1 powers
      iter1 room1 x1 y1 left1 right1 weights1 factors1 sums1)
    (iter, room, x, y, left, right, weights, factors, sums)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::cross]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.cross_loop1.body
  {W : Type} (lamWordInst : lam.Word W)
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize))) (alloc.vec.Vec (Array W 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes W) 512#usize)) sums k1
    let a1 ← lam.eight.total lamWordInst a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::cross]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.cross_loop1
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (Array (lam.eight.Lanes W) 512#usize))
  (out : alloc.vec.Vec (Array W 256#usize)) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.ring.Side.cross_loop1.body lamWordInst sums
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::cross]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.cross
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (store1 : store.Store) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let i := alloc.vec.Vec.len self.entries
  let size ← core.num.Usize.div_ceil i 8#usize
  let room ← lam.eight.Room.new lamWordInst
  let a ← lam.zero lamWordInst
  let i1 ← 8#usize * self.e.m
  let x ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a i1
  let a1 ← lam.zero lamWordInst
  let i2 ← 8#usize * self.e.m
  let y ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a1 i2
  let a2 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let i3 ← 8#usize * self.e.m
  let left ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a2 i3
  let a3 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let i4 ← 8#usize * self.e.m
  let right ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a3 i4
  let a4 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let weights ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a4 8#usize
  let a5 ← lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord lamWordInst)
  let i5 ← 8#usize * self.e.m
  let factors ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a5 i5
  let s := alloc.vec.Vec.deref self.powers
  let powers ← check.ring.spread_all lamWordInst s
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default
      lamWordInst.coredefaultDefaultInst
  let a6 := Array.repeat 512#usize l
  let sums ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize
      (lam.eight.Lanes.Insts.CoreCloneClone
      lamWordInst.coremarkerCopyInst.cloneInst)) a6 65#usize
  let i6 ← core.num.Usize.div_ceil size 8#usize
  let (x1, y1, left1, right1, sums1) ←
    check.ring.Side.cross_loop0 lamWordInst self
      { start := 0#usize, «end» := i6 } self.e.m self.e.low self.weights
      self.entries store1 room x y left right weights factors powers sums
  let out := alloc.vec.Vec.with_capacity (Array W 256#usize) 64#usize
  let out1 ←
    check.ring.Side.cross_loop1 lamWordInst
      { start := 0#usize, «end» := 64#usize } sums1 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) x1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) y1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) left1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) right1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      512#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes lamWordInst))) sums1
  ok out1

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::crossed]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.crossed
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (store1 : store.Store) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array W 256#usize))
  := do
  let b1 ← alloc.vec.Vec.is_empty Global self.entries
  if b1
  then
    let a ← lam.zero lamWordInst
    let i ← b * b
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a i
  else check.ring.Side.cross lamWordInst self store1

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::values]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.values_loop0.body
  {W : Type} (lamWordInst : lam.Word W) (i : Std.Usize) (b : Std.Usize)
  (p : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i1 ← m * b
    let i2 ← i1 + m
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) p i2
    let l ← lam.Lam.of lamWordInst a i
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::values]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.values_loop0
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (b : Std.Usize) (p : alloc.vec.Vec (Array W 256#usize))
  (out : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1) => check.ring.Side.values_loop0.body lamWordInst i b p
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::values]: loop body 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.values_loop1.body
  {W : Type} (lamWordInst : lam.Word W) (i : Std.Usize)
  (p : alloc.vec.Vec (Array W 256#usize))
  (under : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (inner : alloc.vec.Vec (Array W 256#usize)) (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize)) × (alloc.vec.Vec lam.Lam)) ((alloc.vec.Vec (Array W
    256#usize)) × (alloc.vec.Vec lam.Lam)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inner, out))
  | some «at» =>
    let s := alloc.vec.Vec.deref under
    let s1 := alloc.vec.Vec.deref p
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut inner)
    let (a, s3) ← check.ring.at_node lamWordInst s s1 «at» s2
    let l ← lam.Lam.of lamWordInst a i
    let out1 ← alloc.vec.Vec.push out l
    let inner1 := deref_mut_back s3
    ok (cont (iter1, inner1, out1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::values]: loop 1:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.values_loop1
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (p : alloc.vec.Vec (Array W 256#usize))
  (under : alloc.vec.Vec (Array W 256#usize))
  (inner : alloc.vec.Vec (Array W 256#usize)) (out : alloc.vec.Vec lam.Lam) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec lam.Lam))
  := do
  loop
    (fun (iter1, inner1, out1) => check.ring.Side.values_loop1.body lamWordInst
      i p under iter1 inner1 out1)
    (iter, inner, out)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::values]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.values
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (store1 : store.Store) (b : Std.Usize) :
  Result store.Data
  := do
  let p ← check.ring.Side.crossed lamWordInst self store1 b
  let s := alloc.vec.Vec.deref self.x
  let s1 := alloc.vec.Vec.deref self.y
  let sums ← check.ring.pairs lamWordInst s s1 b
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut p)
  let s3 := alloc.vec.Vec.deref sums
  let s4 ← check.ring.join lamWordInst s2 s3 b
  let under ← check.ring.denominators lamWordInst b self.n
  let a ← lam.zero lamWordInst
  let inner ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a b
  let i ← 2#usize * b
  let i1 ← i - 2#usize
  let out := alloc.vec.Vec.with_capacity lam.Lam i1
  let p1 := deref_mut_back s4
  let out1 ←
    check.ring.Side.values_loop0 lamWordInst { start := 1#usize, «end» := b }
      self.n b p1 out
  let i2 ← 2#usize * b
  let i3 ← i2 - 1#usize
  let (inner1, out2) ←
    check.ring.Side.values_loop1 lamWordInst { start := b, «end» := i3 } 
      self.n p1 under inner out1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) p1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) sums
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) inner1
  ok (store.Data.L out2)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::spread_out]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.spread_out_loop.body
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (v : alloc.vec.Vec (Array W 256#usize)) (v1 : alloc.vec.Vec check.Entry)
  (store1 : store.Store) (plain : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (left : alloc.vec.Vec (Array W 256#usize))
  (right : alloc.vec.Vec (Array W 256#usize))
  (x : alloc.vec.Vec (Array W 256#usize))
  (y : alloc.vec.Vec (Array W 256#usize))
  (weighed : alloc.vec.Vec (Array W 256#usize)) (values : Array W 64#usize)
  (wide : Array W 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array
    W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array
    W 256#usize)) × (Array W 64#usize) × (Array W 512#usize)) ((alloc.vec.Vec
    (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec
    (Array W 256#usize)) × (alloc.vec.Vec (Array W 256#usize)) × (Array W
    64#usize) × (Array W 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (left, right, x, y, values, wide))
  | some i =>
    let s := alloc.vec.Vec.deref v1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut y)
    let (i1, s3, s4) ←
      check.ring.column lamWordInst s store1 (self.e.m, i) s1 s2
    let count ← self.e.m * i1
    let s5 := alloc.vec.Vec.deref v1
    let s6 := alloc.vec.Vec.deref v
    let s7 := alloc.vec.Vec.deref plain
    let (s8, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
        (Array W 256#usize)) weighed { «end» := count }
    let s9 ← check.ring.weigh lamWordInst s5 s6 s7 (self.e.m, i) s8
    let x1 := deref_mut_back s3
    let s10 := alloc.vec.Vec.deref x1
    let weighed1 := index_mut_back s9
    let s11 := alloc.vec.Vec.deref weighed1
    let (s12, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice W)) values
        { «end» := count }
    let (s13, wide1, left1) ←
      check.ring.lefts lamWordInst s10 s11 s12 wide left
    let y1 := deref_mut_back1 s4
    let s14 := alloc.vec.Vec.deref y1
    let s15 := alloc.vec.Vec.deref plain
    let values1 := index_mut_back1 s13
    let (s16, index_mut_back2) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice W)) values1
        { «end» := count }
    let (s17, right1) ← check.ring.rights lamWordInst s14 s15 s16 right
    let values2 := index_mut_back2 s17
    ok (cont (iter1, left1, right1, x1, y1, weighed1, values2, wide1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::spread_out]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.spread_out_loop
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array W 256#usize)) (v1 : alloc.vec.Vec check.Entry)
  (store1 : store.Store) (left : alloc.vec.Vec (Array W 256#usize))
  (right : alloc.vec.Vec (Array W 256#usize))
  (x : alloc.vec.Vec (Array W 256#usize))
  (y : alloc.vec.Vec (Array W 256#usize))
  (plain : alloc.vec.Vec (Array W 256#usize))
  (weighed : alloc.vec.Vec (Array W 256#usize)) (values : Array W 64#usize)
  (wide : Array W 512#usize) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W
    256#usize)) × (alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W
    256#usize)) × (Array W 64#usize) × (Array W 512#usize))
  := do
  loop
    (fun (iter1, left1, right1, x1, y1, weighed1, values1, wide1) =>
      check.ring.Side.spread_out_loop.body lamWordInst self v v1 store1 plain
      iter1 left1 right1 x1 y1 weighed1 values1 wide1)
    (iter, left, right, x, y, weighed, values, wide)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::spread_out]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.spread_out
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (store1 : store.Store) («at» : Slice (Array W 256#usize))
  (left : alloc.vec.Vec (Array W 256#usize))
  (right : alloc.vec.Vec (Array W 256#usize)) :
  Result ((alloc.vec.Vec (Array W 256#usize)) × (alloc.vec.Vec (Array W
    256#usize)))
  := do
  let i := alloc.vec.Vec.len self.entries
  let size ← core.num.Usize.div_ceil i 8#usize
  let a ← lam.zero lamWordInst
  let i1 ← 8#usize * self.e.m
  let x ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a i1
  let a1 ← lam.zero lamWordInst
  let i2 ← 8#usize * self.e.m
  let y ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a1 i2
  let s := alloc.vec.Vec.deref self.powers
  let plain ← check.ring.by_powers lamWordInst «at» s 8#usize
  let a2 ← lam.zero lamWordInst
  let i3 ← 8#usize * self.e.m
  let weighed ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) a2 i3
  let t ← lamWordInst.coredefaultDefaultInst.default
  let values := Array.repeat 64#usize t
  let t1 ← lamWordInst.coredefaultDefaultInst.default
  let wide := Array.repeat 512#usize t1
  let (left1, right1, x1, y1, values1, wide1) ←
    check.ring.Side.spread_out_loop lamWordInst self
      { start := 0#usize, «end» := size } self.weights self.entries store1 left
      right x y plain weighed values wide
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst) values1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) x1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) y1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst) wide1
  ok (left1, right1)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::open]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.open
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (store1 : store.Store) (near : Slice (Array W 256#usize)) :
  Result (check.ring.Side W)
  := do
  let i := alloc.vec.Vec.len self.entries
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let i2 ← 256#usize * i1
  let i3 := alloc.vec.Vec.len self.x
  let len ← i2 + i3
  let x := alloc.vec.Vec.with_capacity (Array W 256#usize) len
  let y := alloc.vec.Vec.with_capacity (Array W 256#usize) len
  let (x1, y1) ← check.ring.Side.spread_out lamWordInst self store1 near x y
  let s := alloc.vec.Vec.deref self.x
  let x2 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) x1 s
  let s1 := alloc.vec.Vec.deref self.y
  let y2 ←
    alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 256#usize
      lamWordInst.coremarkerCopyInst.cloneInst) y1 s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) self.x
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      lamWordInst.zeroizeDefaultIsZeroesInst)) self.y
  ok
    {
      self
        with
        weights := (alloc.vec.Vec.new (Array W 256#usize)),
        entries := (alloc.vec.Vec.new check.Entry),
        x := x2,
        y := y2
    }

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::fold]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.fold
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (store1 : store.Store) (kept : Slice lam.Lam) (coin : lam.Lam) :
  Result (Bool × (check.ring.Side W))
  := do
  let i := Slice.len kept
  let i1 ← i / 2#usize
  let b ← i1 + 1#usize
  let s ← lift (Array.to_slice coin)
  let coin1 ← lam.read lamWordInst s
  let k1 ← lam.low lamWordInst coin1
  let b1 ← k.K.is_node k1
  if b1
  then ok (false, self)
  else
    let v ← check.ring.denominators lamWordInst b self.n
    let s1 := alloc.vec.Vec.deref v
    let near ← check.ring.basis lamWordInst s1 coin1
    let i2 ← 2#usize * b
    let i3 ← i2 - 1#usize
    let v1 ← check.ring.denominators lamWordInst i3 self.n
    let s2 := alloc.vec.Vec.deref v1
    let far ← check.ring.basis lamWordInst s2 coin1
    let s3 := alloc.vec.Vec.deref far
    let a ← check.ring.at_coin lamWordInst self.z kept s3
    let s4 := alloc.vec.Vec.deref near
    let v2 ← check.ring.mix lamWordInst self.x s4
    let s5 := alloc.vec.Vec.deref near
    let v3 ← check.ring.mix lamWordInst self.y s5
    let b2 ← alloc.vec.Vec.is_empty Global self.entries
    if b2
    then ok (true, { self with x := v2, y := v3, z := a })
    else
      let s6 := alloc.vec.Vec.deref near
      let self1 ←
        check.ring.Side.open lamWordInst { self with x := v2, y := v3, z := a }
          store1 s6
      ok (true, self1)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::left]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.left
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W) :
  Result store.Data
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
      256#usize)) self.x 0#usize
  let l ← lam.Lam.of lamWordInst a self.n
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ l ] : Array lam.Lam
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (store.Data.L ret)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::tested]: loop body 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.ring.Side.tested_loop.body
  {W : Type} (lamWordInst : lam.Word W) (i : Std.Usize)
  (v : alloc.vec.Vec (Array W 256#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
        256#usize)) v s
    let l ← lam.Lam.of lamWordInst a i
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, out1))

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::tested]: loop 0:
    Source: 'seed-engine/src/check/ring.rs' -/
@[rust_loop]
def _root_.seed_engine.check.ring.Side.tested_loop
  {W : Type} (lamWordInst : lam.Word W) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (v : alloc.vec.Vec (Array W 256#usize))
  (out : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1) => check.ring.Side.tested_loop.body lamWordInst i v
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::ring::{seed_engine::check::ring::Side<W>}::tested]:
    Source: 'seed-engine/src/check/ring.rs' -/
def _root_.seed_engine.check.ring.Side.tested
  {W : Type} (lamWordInst : lam.Word W) (self : check.ring.Side W)
  (plan : program.Plan) (folds : program.Folds) (store1 : store.Store) :
  Result store.Data
  := do
  let i := alloc.vec.Vec.len self.others
  let i1 ← 2#usize + i
  let out := alloc.vec.Vec.with_capacity lam.Lam i1
  match folds.last with
  | none =>
    let a ← lam.zero lamWordInst
    let a1 ← lam.minus lamWordInst a self.z
    let l ← lam.Lam.of lamWordInst a1 self.n
    let out1 ← alloc.vec.Vec.push out l
    let i2 := alloc.vec.Vec.len self.others
    let out2 ←
      check.ring.Side.tested_loop lamWordInst { start := 0#usize, «end» := i2 }
        self.n self.others out1
    ok (store.Data.L out2)
  | some p =>
    let (_, place) := p
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        plan.steps place
    match s.public with
    | none => ok (store.Data.L out)
    | some «public» =>
      let d ← store.Store.public store1 «public»
      let s1 ← store.Data.l d
      let l ← Slice.index_usize s1 0#usize
      let s2 ← lift (Array.to_slice l)
      let x ← lam.read lamWordInst s2
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
          256#usize)) self.x 0#usize
      let a1 ← lam.minus lamWordInst a x
      let l1 ← lam.Lam.of lamWordInst a1 self.n
      let out1 ← alloc.vec.Vec.push out l1
      let a2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array W
          256#usize)) self.y 0#usize
      let a3 ← lam.times lamWordInst x a2
      let a4 ← lam.minus lamWordInst a3 self.z
      let l2 ← lam.Lam.of lamWordInst a4 self.n
      let out2 ← alloc.vec.Vec.push out1 l2
      ok (store.Data.L out2)

end seed_engine
