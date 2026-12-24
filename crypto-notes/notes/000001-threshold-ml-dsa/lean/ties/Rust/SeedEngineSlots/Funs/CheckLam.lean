-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSlots.Types
import Rust.SeedEngineSlots.Funs.CheckRing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::lam::DRAWN]
    Source: 'seed-engine/src/check/lam.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.lam.DRAWN : Std.Usize := 22#usize

/-- [seed_engine::check::lam::narrow]: loop body 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.lam.narrow_loop.body
  (v : Slice lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize v i
    let s ← lift (Array.to_slice l)
    let a ← lam.read U32.Insts.Seed_engineLamWord s
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [seed_engine::check::lam::narrow]: loop 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.check.lam.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice lam.Lam)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.lam.narrow_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::check::lam::narrow]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.check.lam.narrow
  (v : Slice lam.Lam) : Result (alloc.vec.Vec (Array Std.U32 256#usize)) := do
  let i := Slice.len v
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i
  let i1 := Slice.len v
  check.lam.narrow_loop { start := 0#usize, «end» := i1 } v out

/-- [seed_engine::check::lam::widen]: loop body 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.lam.widen_loop.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) («to» : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let l ← lam.Lam.of U32.Insts.Seed_engineLamWord a 32#usize
    let to1 ← alloc.vec.Vec.push «to» l
    ok (cont (iter1, to1))

/-- [seed_engine::check::lam::widen]: loop 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.check.lam.widen_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) («to» : alloc.vec.Vec lam.Lam)
  :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, to1) => check.lam.widen_loop.body v iter1 to1)
    (iter, «to»)

/-- [seed_engine::check::lam::widen]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.check.lam.widen
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) («to» : alloc.vec.Vec lam.Lam)
  :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec lam.Lam))
  := do
  let i := alloc.vec.Vec.len v
  let to1 ← check.lam.widen_loop { start := 0#usize, «end» := i } v «to»
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  ok (v1, to1)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop body 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0.body
  (w : Slice lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (lam.eight.Lanes Std.U32) 256#usize))) (alloc.vec.Vec (Array
    (lam.eight.Lanes Std.U32) 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some m =>
    let l ← Slice.index_usize w m
    let s ← lift (Array.to_slice l)
    let a ← lam.read U32.Insts.Seed_engineLamWord s
    let a1 ← lam.eight.spread U32.Insts.Seed_engineLamWord a
    let weights1 ← alloc.vec.Vec.push weights a1
    ok (cont (iter1, weights1))

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice lam.Lam)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)) :
  Result (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  := do
  loop
    (fun (iter1, weights1) =>
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0.body w iter1 weights1)
    (iter, weights)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop body 3:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0.body
  (v : Slice lam.Lam) (size : Std.Usize) (run1 : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (lam.eight.Lanes Std.U32) 256#usize))) (alloc.vec.Vec (Array
    (lam.eight.Lanes Std.U32) 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some l =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 256#usize)) part 0#usize
    let i ← m * size
    let i1 ← 8#usize * run1
    let i2 ← i + i1
    let i3 ← i2 + l
    let l1 ← Slice.index_usize v i3
    let s ← lift (Array.to_slice l1)
    let a1 ← lam.read U32.Insts.Seed_engineLamWord s
    let a2 ← lam.eight.put U32.Insts.Seed_engineLamWord a l a1
    let part1 := index_mut_back a2
    ok (cont (iter1, part1))

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop 3:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice lam.Lam)
  (size : Std.Usize)
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (run1 : Std.Usize) (m : Std.Usize) :
  Result (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  := do
  loop
    (fun (iter1, part1) =>
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0.body v size
      run1 m iter1 part1)
    (iter, part)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop body 2:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body
  (v : Slice lam.Lam) (size : Std.Usize)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (run1 : Std.Usize) (here : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (room : lam.eight.Room Std.U32)
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 512#usize))
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (lam.eight.Room
    Std.U32) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 512#usize)) ×
    (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)))
    ((lam.eight.Room Std.U32) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32)
    512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (room, sum, part))
  | some m =>
    let part1 ←
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0_loop0
        { start := 0#usize, «end» := here } v size part run1 m
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 512#usize)) sum 0#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 256#usize)) weights m
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 256#usize)) part1 0#usize
    let (room1, a3) ←
      lam.eight.Room.add U32.Insts.Seed_engineLamWord room a a1 a2
    let sum1 := index_mut_back a3
    ok (cont (iter1, room1, sum1, part1))

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop 2:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice lam.Lam)
  (size : Std.Usize)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (room : lam.eight.Room Std.U32)
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 512#usize))
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (run1 : Std.Usize) (here : Std.Usize) :
  Result ((lam.eight.Room Std.U32) × (alloc.vec.Vec (Array (lam.eight.Lanes
    Std.U32) 512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32)
    256#usize)))
  := do
  loop
    (fun (iter1, room1, sum1, part1) =>
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0.body v size weights
      run1 here iter1 room1 sum1 part1)
    (iter, room, sum, part)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop body 4:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1.body
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (run1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 256#usize)) part 0#usize
    let a1 ← lam.eight.take U32.Insts.Seed_engineLamWord a l
    let l1 ← lam.Lam.of U32.Insts.Seed_engineLamWord a1 32#usize
    let i ← 8#usize * run1
    let i1 ← i + l
    let s ← Slice.update v i1 l1
    ok (cont (iter1, s))

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop 4:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Slice lam.Lam)
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (run1 : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, v1) =>
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1.body part run1 iter1
      v1)
    (iter, v)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop body 1:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1.body
  (w : Slice lam.Lam) (size : Std.Usize) (count : Std.Usize)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (iter : core.ops.range.Range Std.Usize) (v : Slice lam.Lam)
  (room : lam.eight.Room Std.U32)
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 512#usize))
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam) ×
    (lam.eight.Room Std.U32) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32)
    512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)))
    ((Slice lam.Lam) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32)
    512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, sum, part))
  | some run1 =>
    let i ← 8#usize * run1
    let i1 ← count - i
    let here ←
      if i1 < 8#usize
      then do
           let i2 ← 8#usize * run1
           count - i2
      else ok 8#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 512#usize)) sum 0#usize
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let l ←
      lam.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
    let s1 ←
      core.slice.Slice.fill (lam.eight.Lanes.Insts.CoreCloneClone
        core.clone.CloneU32) s l
    let i2 := Slice.len w
    let a1 := to_slice_mut_back s1
    let sum1 := index_mut_back a1
    let (room1, sum2, part1) ←
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop0
        { start := 0#usize, «end» := i2 } v size weights room sum1 part run1
        here
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 512#usize)) sum2 0#usize
    let a3 ←
      lam.reduce (lam.eight.Lanes.Insts.Seed_engineLamWord
        U32.Insts.Seed_engineLamWord) a2
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (lam.eight.Lanes Std.U32) 256#usize)) part1 0#usize
    let part2 := index_mut_back1 a3
    let v1 ←
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1_loop1
        { start := 0#usize, «end» := here } v part2 run1
    ok (cont (iter1, v1, room1, sum2, part2))

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]: loop 1:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1
  (iter : core.ops.range.Range Std.Usize) (v : Slice lam.Lam)
  (w : Slice lam.Lam) (size : Std.Usize) (count : Std.Usize)
  (weights : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize))
  (room : lam.eight.Room Std.U32)
  (sum : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 512#usize))
  (part : alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)) :
  Result ((Slice lam.Lam) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32)
    512#usize)) × (alloc.vec.Vec (Array (lam.eight.Lanes Std.U32) 256#usize)))
  := do
  loop
    (fun (iter1, v1, room1, sum1, part1) =>
      lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1.body w size count weights
      iter1 v1 room1 sum1 part1)
    (iter, v, room, sum, part)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::mix]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.mix
  (v : Slice lam.Lam) (w : Slice lam.Lam) (size : Std.Usize)
  (count : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  let i := Slice.len w
  let weights :=
    alloc.vec.Vec.with_capacity (Array (lam.eight.Lanes Std.U32) 256#usize) i
  let room ← lam.eight.Room.new U32.Insts.Seed_engineLamWord
  let l ←
    lam.eight.Lanes.Insts.CoreDefaultDefault.default core.default.DefaultU32
  let a := Array.repeat 512#usize l
  let sum ←
    alloc.vec.from_elem (core.clone.CloneArray 512#usize
      (lam.eight.Lanes.Insts.CoreCloneClone core.clone.CloneU32)) a 1#usize
  let a1 ←
    lam.zero (lam.eight.Lanes.Insts.Seed_engineLamWord
      U32.Insts.Seed_engineLamWord)
  let part ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize
      (lam.eight.Lanes.Insts.CoreCloneClone core.clone.CloneU32)) a1 1#usize
  let i1 := Slice.len w
  let weights1 ←
    lam.Lam.Insts.Seed_engineCheckWhole.mix_loop0
      { start := 0#usize, «end» := i1 } w weights
  let i2 ← core.num.Usize.div_ceil count 8#usize
  let (v1, sum1, part1) ←
    lam.Lam.Insts.Seed_engineCheckWhole.mix_loop1
      { start := 0#usize, «end» := i2 } v w size count weights1 room sum part
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      512#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
      U32.Insts.Seed_engineLamWord))) sum1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket
      (lam.eight.Lanes.Insts.ZeroizeDefaultIsZeroes
      U32.Insts.Seed_engineLamWord))) part1
  ok v1

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::wrap]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.wrap
  (v : alloc.vec.Vec lam.Lam) : Result store.Data := do
  ok (store.Data.L v)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::of]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.of
  (data : store.Data) : Result (Slice lam.Lam) := do
  store.Data.l data

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::dot]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.dot
  (a : Slice lam.Lam) (b : Slice lam.Lam) : Result lam.Lam := do
  let x ← check.lam.narrow a
  let i := Slice.len a
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      lam.Lam) b { «end» := i }
  let y ← check.lam.narrow s
  let i1 := Slice.len a
  let sum ←
    if i1 < 6#usize
    then
      do
      let s1 := alloc.vec.Vec.deref x
      let s2 := alloc.vec.Vec.deref y
      let a1 ← lam.dot U32.Insts.Seed_engineLamWord s1 s2
      let y1 ←
        lift (Std.Array.to_slice (Array.make 1#usize [ a1 ] : Array (Array
          Std.U32 256#usize) 1#usize))
      ok (alloc.slice.Slice.into_vec y1)
    else
      let s1 := alloc.vec.Vec.deref x
      let s2 := alloc.vec.Vec.deref y
      check.ring.firm.pairs_of s1 s2 1#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
      256#usize)) sum 0#usize
  let out ← lam.Lam.of U32.Insts.Seed_engineLamWord a1 32#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) x
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) y
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) sum
  ok out

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::basis]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.basis
  (n : Std.Usize) («at» : lam.Lam) : Result (alloc.vec.Vec lam.Lam) := do
  let out := alloc.vec.Vec.with_capacity lam.Lam n
  let s ← lift (Array.to_slice «at»)
  let a ← lam.read U32.Insts.Seed_engineLamWord s
  let v ← check.ring.firm.basis_at n a
  let (_, out1) ← check.lam.widen v out
  ok out1

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::is_node]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.is_node
  (self : lam.Lam) : Result Bool := do
  let k1 ← lam.low U64.Insts.Seed_engineLamWord self
  k.K.is_node k1

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::node]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.node
  (m : Std.Usize) : Result lam.Lam := do
  let a ← check.ring.firm.node_at m
  lam.Lam.of U32.Insts.Seed_engineLamWord a 32#usize

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::draw_many]: loop body 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.draw_many_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec lam.Lam)) (mldsa.keccak.Stream × (alloc.vec.Vec lam.Lam)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, out))
  | some _ =>
    let (l, s1) ← lam.Lam.draw s check.lam.DRAWN
    let out1 ← alloc.vec.Vec.push out l
    ok (cont (iter1, s1, out1))

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::draw_many]: loop 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.draw_many_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec lam.Lam) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec lam.Lam))
  := do
  loop
    (fun (iter1, s1, out1) =>
      lam.Lam.Insts.Seed_engineCheckWhole.draw_many_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::draw_many]:
    Source: 'seed-engine/src/check/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.draw_many
  (s : mldsa.keccak.Stream) (count : Std.Usize) (out : alloc.vec.Vec lam.Lam) :
  Result (mldsa.keccak.Stream × (alloc.vec.Vec lam.Lam))
  := do
  lam.Lam.Insts.Seed_engineCheckWhole.draw_many_loop
    { start := 0#usize, «end» := count } s out

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::times]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.times
  (self : lam.Lam) (b : lam.Lam) : Result lam.Lam := do
  lam.Lam.times self b 32#usize

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::minus]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.minus
  (self : lam.Lam) (b : lam.Lam) : Result lam.Lam := do
  lam.Lam.minus self b 32#usize

/-- [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}::plus]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole.plus
  (self : lam.Lam) (b : lam.Lam) : Result lam.Lam := do
  lam.Lam.plus self b 32#usize

/-- Trait implementation: [seed_engine::check::lam::{impl seed_engine::check::Whole for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/check/lam.rs' -/
@[reducible]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckWhole : check.Whole lam.Lam := {
  coremarkerCopyInst := lam.Lam.Insts.CoreMarkerCopy
  zeroizeDefaultIsZeroesInst := lam.Lam.Insts.ZeroizeDefaultIsZeroes
  plus := lam.Lam.Insts.Seed_engineCheckWhole.plus
  minus := lam.Lam.Insts.Seed_engineCheckWhole.minus
  times := lam.Lam.Insts.Seed_engineCheckWhole.times
  draw_many := lam.Lam.Insts.Seed_engineCheckWhole.draw_many
  node := lam.Lam.Insts.Seed_engineCheckWhole.node
  is_node := lam.Lam.Insts.Seed_engineCheckWhole.is_node
  basis := lam.Lam.Insts.Seed_engineCheckWhole.basis
  dot := lam.Lam.Insts.Seed_engineCheckWhole.dot
  of := lam.Lam.Insts.Seed_engineCheckWhole.of
  wrap := lam.Lam.Insts.Seed_engineCheckWhole.wrap
  mix := lam.Lam.Insts.Seed_engineCheckWhole.mix
}

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::second]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.second
  (p : program.Plan) (s : store.Store) (g : check.Groups lam.Lam)
  (s1 : Slice lam.Lam) (s2 : Slice lam.Lam) :
  Result (Slice lam.Lam)
  := do
  ok s2

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::fold]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.fold
  (plan : program.Plan) (store1 : store.Store) (g : check.Groups lam.Lam)
  («at» : Slice lam.Lam) (s : Slice lam.Lam) (x : alloc.vec.Vec lam.Lam)
  (y : alloc.vec.Vec lam.Lam) :
  Result ((alloc.vec.Vec lam.Lam) × (alloc.vec.Vec lam.Lam))
  := do
  let e ← keys.Terms.small plan.terms
  let s1 := alloc.vec.Vec.deref g.entries
  let s2 := alloc.vec.Vec.deref g.weights
  let v ← check.lam.narrow s2
  let v1 ← check.lam.narrow «at»
  let s3 := alloc.vec.Vec.deref v1
  let (a, b) ← check.ring.firm.spread_of e store1 (s1, v) s3
  let (_, x1) ← check.lam.widen a x
  let (_, y1) ← check.lam.widen b y
  ok (x1, y1)

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::cross]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.cross
  (plan : program.Plan) (store1 : store.Store) (g : check.Groups lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  let out := alloc.vec.Vec.with_capacity lam.Lam 64#usize
  let s ← keys.Terms.small plan.terms
  let s1 := alloc.vec.Vec.deref g.entries
  let s2 := alloc.vec.Vec.deref g.weights
  let v ← check.lam.narrow s2
  let v1 ← check.ring.firm.cross_of s store1 s1 v
  let (_, out1) ← check.lam.widen v1 out
  ok out1

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::pairs]: loop body 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.pairs_loop.body
  (all : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (sums : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let l ← Slice.index_usize sums i
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) all i
    let l1 ← lam.Lam.of U32.Insts.Seed_engineLamWord a 32#usize
    let l2 ← lam.Lam.plus l l1 32#usize
    let s ← Slice.update sums i l2
    ok (cont (iter1, s))

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::pairs]: loop 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice lam.Lam)
  (all : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, sums1) => lam.Lam.Insts.Seed_engineCheckBig.pairs_loop.body
      all iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::pairs]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.pairs
  (x : Slice lam.Lam) (y : Slice lam.Lam) (blocks : Std.Usize) (i : Std.Usize)
  (sums : Slice lam.Lam) :
  Result (Slice lam.Lam)
  := do
  let a ← check.lam.narrow x
  let b ← check.lam.narrow y
  let s := alloc.vec.Vec.deref a
  let s1 := alloc.vec.Vec.deref b
  let all ← check.ring.firm.pairs_of s s1 blocks
  let i1 := Slice.len sums
  let sums1 ←
    lam.Lam.Insts.Seed_engineCheckBig.pairs_loop
      { start := 0#usize, «end» := i1 } sums all
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) b
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) all
  ok sums1

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::starred]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.starred
  (plan : program.Plan) (store1 : store.Store) (line : program.Line)
  (w : Slice lam.Lam) (x : alloc.vec.Vec lam.Lam) (y : alloc.vec.Vec lam.Lam) :
  Result ((alloc.vec.Vec lam.Lam) × (alloc.vec.Vec lam.Lam))
  := do
  match line.form.star with
  | none => ok (x, y)
  | some star =>
    let i ← core.num.Usize.div_ceil line.count 256#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice lam.Lam) w { «end» := i }
    let w1 ← check.lam.narrow s
    let s1 ← keys.Terms.small plan.terms
    let (a, b) ← check.ring.firm.star_of s1 store1 star w1
    let (_, x1) ← check.lam.widen a x
    let (_, y1) ← check.lam.widen b y
    ok (x1, y1)

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::lower]: loop body 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop_body]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.lower_loop.body
  («by» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let l ← Slice.index_usize weights i1
    let i3 ← Array.index_usize l i2
    let i4 ← i3 <<< «by»
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← i / 256#usize
    let i7 ← i % 256#usize
    let (l1, index_mut_back) ← Slice.index_mut_usize weights i6
    let i8 ← lift (UScalar.cast .U64 i5)
    let a ← Array.update l1 i7 i8
    let s := index_mut_back a
    ok (cont (iter1, s))

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::lower]: loop 0:
    Source: 'seed-engine/src/check/lam.rs' -/
@[rust_loop]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.lower_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice lam.Lam)
  («by» : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, weights1) => lam.Lam.Insts.Seed_engineCheckBig.lower_loop.body
      «by» iter1 weights1)
    (iter, weights)

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::lower]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.lower
  (weights : Slice lam.Lam) (small1 : program.Ring) (whole : program.Ring) :
  Result (Slice lam.Lam)
  := do
  let «by» ←
    match small1 with
    | program.Ring.Bit => ok 0#usize
    | program.Ring.Residue => ok 0#usize
    | program.Ring.K => ok 0#usize
    | program.Ring.F => ok 0#usize
    | program.Ring.Z low =>
      match whole with
      | program.Ring.Bit => ok 0#usize
      | program.Ring.Residue => ok 0#usize
      | program.Ring.K => ok 0#usize
      | program.Ring.F => ok 0#usize
      | program.Ring.Z _ => ok 0#usize
      | program.Ring.L n => n - low
      | program.Ring.P => ok 0#usize
      | program.Ring.Six => ok 0#usize
      | program.Ring.Short => ok 0#usize
      | program.Ring.P26 => ok 0#usize
      | program.Ring.Large => ok 0#usize
      | program.Ring.Large6 => ok 0#usize
    | program.Ring.L _ => ok 0#usize
    | program.Ring.P => ok 0#usize
    | program.Ring.Six => ok 0#usize
    | program.Ring.Short => ok 0#usize
    | program.Ring.P26 => ok 0#usize
    | program.Ring.Large => ok 0#usize
    | program.Ring.Large6 => ok 0#usize
  let i := Slice.len weights
  let i1 ← 256#usize * i
  lam.Lam.Insts.Seed_engineCheckBig.lower_loop
    { start := 0#usize, «end» := i1 } weights «by»

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::rows]:
    Source: 'seed-engine/src/check/lam.rs' -/
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.rows
  (plan : program.Plan) (store1 : store.Store) (line : program.Line)
  (weights : Slice lam.Lam) (products : Bool) :
  Result lam.Lam
  := do
  let i ← core.num.Usize.div_ceil line.count 256#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      lam.Lam) weights { «end» := i }
  let weights1 ← check.lam.narrow s
  let s1 ← keys.Terms.small plan.terms
  let s2 := alloc.vec.Vec.deref weights1
  let a ← check.ring.firm.rows_of s1 store1 line s2 products
  lam.Lam.of U32.Insts.Seed_engineLamWord a 32#usize

/-- [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}::PACK]
    Source: 'seed-engine/src/check/lam.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.lam.Lam.Insts.Seed_engineCheckBig.PACK : Std.Usize := 256#usize

/-- Trait implementation: [seed_engine::check::lam::{impl seed_engine::check::Big for seed_engine::lam::Lam}]
    Source: 'seed-engine/src/check/lam.rs' -/
@[reducible]
impl_def lam.Lam.Insts.Seed_engineCheckBig : check.Big lam.Lam := {
  PACK := ok lam.Lam.Insts.Seed_engineCheckBig.PACK
  WholeInst := lam.Lam.Insts.Seed_engineCheckWhole
  rows := lam.Lam.Insts.Seed_engineCheckBig.rows
  joined := check.Big.joined.default lam.Lam.Insts.Seed_engineCheckBig
  star := check.Big.star.default
  lower := lam.Lam.Insts.Seed_engineCheckBig.lower
  starred := lam.Lam.Insts.Seed_engineCheckBig.starred
  pairs := lam.Lam.Insts.Seed_engineCheckBig.pairs
  cross := lam.Lam.Insts.Seed_engineCheckBig.cross
  fold := lam.Lam.Insts.Seed_engineCheckBig.fold
  second := lam.Lam.Insts.Seed_engineCheckBig.second
}

end seed_engine
