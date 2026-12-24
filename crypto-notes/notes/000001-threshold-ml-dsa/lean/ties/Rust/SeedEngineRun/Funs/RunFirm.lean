-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineRun.Types
import Rust.SeedEngineRun.Funs.Run
import Rust.SeedEngineRun.Funs.RunState
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.MixedEq
import Rust.Std.Extra.SliceDefault
import Rust.Std.Extra.VecClear
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::run::firm::{impl core::ops::drop::Drop for seed_engine::run::firm::Pending}::drop]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Pending.Insts.CoreOpsDropDrop.drop
  (self : run.firm.Pending) : Result run.firm.Pending := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.entry
  ok { self with entry := v }

/-- Trait implementation: [seed_engine::run::firm::{impl core::ops::drop::Drop for seed_engine::run::firm::Pending}]
    Source: 'seed-engine/src/run/firm.rs' -/
@[reducible]
def _root_.seed_engine.run.firm.Pending.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  run.firm.Pending := {
  drop := run.firm.Pending.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::run::firm::{impl core::ops::drop::Drop for seed_engine::run::firm::State}::drop]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.State.Insts.CoreOpsDropDrop.drop
  (self : run.firm.State) : Result run.firm.State := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.coins
  ok { self with coins := a }

/-- Trait implementation: [seed_engine::run::firm::{impl core::ops::drop::Drop for seed_engine::run::firm::State}]
    Source: 'seed-engine/src/run/firm.rs' -/
@[reducible]
def _root_.seed_engine.run.firm.State.Insts.CoreOpsDropDrop : core.ops.drop.Drop run.firm.State
  := {
  drop := run.firm.State.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::run::firm::{seed_engine::run::firm::State}::new]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.State.new
  (crew : Option firm.crew.Crew) (phase : run.firm.Phase)
  (name1 : Array Std.U8 64#usize) (coins : Array Std.U8 64#usize) :
  Result run.firm.State
  := do
  let a := Array.repeat 32#usize 0#u8
  let key := Array.repeat 2#usize a
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut key)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← lift (Array.to_slice coins)
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s2
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ name1 ] : Array (Array
      Std.U8 64#usize) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] :
      Array (alloc.vec.Vec Std.U8) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let s4 := as_flattened_mut_back s3
  let key1 := to_slice_mut_back s4
  ok
    {
      crew,
      phase,
      views := ret,
      sent := ret1,
      passed := (alloc.vec.Vec.new Bool),
      coins := key1,
      pending := none,
      spreads :=
        (alloc.vec.Vec.new (Std.Usize × Std.Usize × check.slots.Spread)),
      appended := (alloc.vec.Vec.new Std.U8)
    }

/-- [seed_engine::run::firm::{seed_engine::run::firm::State}::kill]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.State.kill (self : run.firm.State) : Result run.firm.State := do
  let v ← alloc.vec.Vec.clear Global self.spreads
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.coins
  ok
    {
      self
        with
        phase := run.firm.Phase.Dead, coins := a, pending := none, spreads := v
    }

/-- [seed_engine::run::firm::{seed_engine::run::firm::State}::secret]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.State.secret
  (self : run.firm.State) (number : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← lift (UScalar.cast .U32 number)
  let number1 ← lift (core.num.U32.to_le_bytes i)
  let a ← Array.index_usize self.coins 0#usize
  let a1 ← Array.index_usize self.coins 1#usize
  let s ← lift (Array.to_slice a1)
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      64#usize)) self.views 0#usize
  let s1 ← lift (Array.to_slice a2)
  let s2 ← lift (Array.to_slice number1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.short a (Rust.toStr "seed-engine/firm-salt") s3

/-- [seed_engine::run::firm::add_pad]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.add_pad_loop0.body
  («at» : Std.Usize) (bytes : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← «at» + i
    let i2 ← Slice.index_usize bytes i1
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) x
        i
    let i4 ← lift (i3 ^^^ i2)
    let x1 := index_mut_back i4
    ok (cont (iter1, x1))

/-- [seed_engine::run::firm::add_pad]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.add_pad_loop0
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (bytes : Slice Std.U8) (x : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, x1) => run.firm.add_pad_loop0.body «at» bytes iter1 x1)
    (iter, x)

/-- [seed_engine::run::firm::add_pad]: loop body 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.add_pad_loop1.body
  («at» : Std.Usize) (add : Bool) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      if add
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ← «at» + i
        let i4 ← Slice.index_usize values i3
        mldsa.ring.add i2 i4
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ← «at» + i
        let i4 ← Slice.index_usize values i3
        mldsa.ring.sub i2 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) x
        i
    let x1 := index_mut_back i1
    ok (cont (iter1, x1))

/-- [seed_engine::run::firm::add_pad]: loop 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.add_pad_loop1
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (add : Bool)
  (values : Slice Std.U32) (x : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1) => run.firm.add_pad_loop1.body «at» add values iter1 x1)
    (iter, x)

/-- [seed_engine::run::firm::add_pad]: loop body 2:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.add_pad_loop2.body
  (whole : Bool) («at» : Std.Usize) (add : Bool) (values : Slice Std.U32)
  (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) values
        { start := «at» }
    let i1 ← if whole
             then ok 0#usize
             else ok (alloc.vec.Vec.len x)
    let pad ← firm.pads.value s n i i1
    let i2 ←
      if add
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        ok (core.num.U64.wrapping_add i3 pad)
      else
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x
            i
        ok (core.num.U64.wrapping_sub i3 pad)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) x
        i
    let x1 := index_mut_back i2
    ok (cont (iter1, x1))

/-- [seed_engine::run::firm::add_pad]: loop 2:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.add_pad_loop2
  (iter : core.ops.range.Range Std.Usize) (whole : Bool) («at» : Std.Usize)
  (add : Bool) (values : Slice Std.U32) (x : alloc.vec.Vec Std.U64)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, x1) => run.firm.add_pad_loop2.body whole «at» add values n
      iter1 x1)
    (iter, x)

/-- [seed_engine::run::firm::add_pad]: loop body 3:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.add_pad_loop3.body
  («at» : Std.Usize) (add : Bool) (values : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      if add
      then
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ← «at» + i
        let i4 ← Slice.index_usize values i3
        fp.add i2 i4
      else
        do
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) x
            i
        let i3 ← «at» + i
        let i4 ← Slice.index_usize values i3
        fp.sub i2 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) x
        i
    let x1 := index_mut_back i1
    ok (cont (iter1, x1))

/-- [seed_engine::run::firm::add_pad]: loop 3:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.add_pad_loop3
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (add : Bool)
  (values : Slice Std.U32) (x : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, x1) => run.firm.add_pad_loop3.body «at» add values iter1 x1)
    (iter, x)

/-- [seed_engine::run::firm::add_pad]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.add_pad
  (part : terms.Part) (whole : Bool) (p : ((Slice Std.U8) × (Slice Std.U32)))
  («at» : Std.Usize) (add : Bool) :
  Result terms.Part
  := do
  let (bytes, values) := p
  match part with
  | terms.Part.Bytes x =>
    let i := alloc.vec.Vec.len x
    let x1 ←
      run.firm.add_pad_loop0 { start := 0#usize, «end» := i } «at» bytes x
    ok (terms.Part.Bytes x1)
  | terms.Part.Values x =>
    let i := alloc.vec.Vec.len x
    let x1 ←
      run.firm.add_pad_loop1 { start := 0#usize, «end» := i } «at» add values x
    ok (terms.Part.Values x1)
  | terms.Part.Wide x n =>
    let i := alloc.vec.Vec.len x
    let x1 ←
      run.firm.add_pad_loop2 { start := 0#usize, «end» := i } whole «at» add
        values x n
    ok (terms.Part.Wide x1 n)
  | terms.Part.Primes _ => ok part
  | terms.Part.Short x =>
    let i := alloc.vec.Vec.len x
    let x1 ←
      run.firm.add_pad_loop3 { start := 0#usize, «end» := i } «at» add values x
    ok (terms.Part.Short x1)
  | terms.Part.Large _ => ok part

/-- [seed_engine::run::firm::unmask]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.unmask_loop.body
  (first : program.Wire) («to» : program.Wire) (r : program.Ring)
  (v : alloc.vec.Vec (program.Wire × program.Wire)) (shown : store.Data)
  (run1 : Bool) (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done store1)
  | some k1 =>
    let (mask, out) ←
      if k1 = 0#usize
      then ok (first, «to»)
      else
        do
        let i ← k1 - 1#usize
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (program.Wire × program.Wire)) v i
    let (store2, mask1, points) ←
      if run1
      then
        do
        let d ← store.Store.point store1 mask
        let points1 ← firm.mirror.copy d
        ok (store1, mask, points1)
      else
        do
        let (d, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) store1.points mask
        let (points1, d1) := core.mem.replace d store.Data.None
        let v1 := index_mut_back d1
        ok ({ store1 with points := v1 }, mask, points1)
    let points1 ← terms.shift points shown r
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store2.points out
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) store2.values mask1
    let v1 := index_mut_back1 store.Data.None
    let v2 := index_mut_back points1
    ok (cont (iter1, { store2 with points := v2, values := v1 }))

/-- [seed_engine::run::firm::unmask]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.unmask_loop
  (first : program.Wire) («to» : program.Wire)
  (iter : core.ops.range.Range Std.Usize) (store1 : store.Store)
  (r : program.Ring) (v : alloc.vec.Vec (program.Wire × program.Wire))
  (shown : store.Data) (run1 : Bool) :
  Result store.Store
  := do
  loop
    (fun (iter1, store2) => run.firm.unmask_loop.body first «to» r v shown run1
      iter1 store2)
    (iter, store1)

/-- [seed_engine::run::firm::unmask]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.unmask
  (store1 : store.Store) (step : program.Step) (shown : store.Data)
  (run1 : Bool) :
  Result store.Store
  := do
  match step.mask with
  | none => ok store1
  | some first =>
    match step.out with
    | none => ok store1
    | some «to» =>
      let i := alloc.vec.Vec.len step.also
      let i1 ← 1#usize + i
      run.firm.unmask_loop first «to» { start := 0#usize, «end» := i1 } store1
        step.ring step.also shown run1

/-- [seed_engine::run::firm::entries]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.entries_loop.body
  (all : Slice Std.Usize) (me : Std.Usize) (own : Slice Std.U8)
  (list : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize all i
    if i1 = me
    then
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 own
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1, «at»))
    else
      let i2 := Slice.len own
      let i3 ← «at» + i2
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) list
          { start := «at», «end» := i3 }
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let out1 ← alloc.vec.Vec.push out v
      let i4 := Slice.len own
      let at1 ← «at» + i4
      ok (cont (iter1, out1, at1))

/-- [seed_engine::run::firm::entries]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.entries_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (me : Std.Usize) (own : Slice Std.U8) (list : Slice Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1, at1) => run.firm.entries_loop.body all me own list iter1
      out1 at1)
    (iter, out, «at»)

/-- [seed_engine::run::firm::entries]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.entries
  (all : Slice Std.Usize) (me : Std.Usize) (own : Slice Std.U8)
  (list : Slice Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len all
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let i1 := Slice.len all
  run.firm.entries_loop { start := 0#usize, «end» := i1 } all me own list out
    0#usize

/-- [seed_engine::run::firm::fold_one]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.fold_one
  (state : run.firm.State) (plan : program.Plan) (store1 : store.Store)
  (p : (Std.Usize × Std.Usize)) (without : Std.U64) :
  Result (Bool × run.firm.State)
  := do
  let (i, r) := p
  let (check1, _, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.Usize × check.slots.Spread)) state.spreads i
  let (_, ring, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
      Std.Usize × check.slots.Spread)) state.spreads i
  let s ← program.firm.Plan.tallies plan
  let t ← Slice.index_usize s check1
  let test ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.firm.Test) t.tests ring
  let i1 ← r - test.weighed
  let i2 := alloc.vec.Vec.len test.levels
  if i1 > i2
  then ok (true, state)
  else
    let i3 ← rule.LEVEL_COINS
    let b ← rule.off without i3
    let before ← lift (UScalar.cast_fromBool .Usize b)
    let i4 ← r - before
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) state.views i4
    let coins ← firm.tally.coins a check1 test.ring
    let ((i5, i6, s1), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.Usize
        × Std.Usize × check.slots.Spread)) state.spreads i
    let i7 ← r - test.weighed
    let i8 ← i7 - 1#usize
    let (b1, s2, _) ← check.slots.Spread.fold s1 plan test store1 i8 coins
    let v := index_mut_back (i5, i6, s2)
    ok (b1, { state with spreads := v })

/-- [seed_engine::run::firm::fold_all]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.fold_all_loop.body
  (plan : program.Plan) (store1 : store.Store) (r : Std.Usize)
  (without : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (state : run.firm.State) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.firm.State) (Bool
    × run.firm.State))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (true, state))
  | some i =>
    let (b, state1) ← run.firm.fold_one state plan store1 (i, r) without
    if b
    then ok (cont (iter1, state1))
    else ok (done (false, state1))

/-- [seed_engine::run::firm::fold_all]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.fold_all_loop
  (iter : core.ops.range.Range Std.Usize) (state : run.firm.State)
  (plan : program.Plan) (store1 : store.Store) (r : Std.Usize)
  (without : Std.U64) :
  Result (Bool × run.firm.State)
  := do
  loop
    (fun (iter1, state1) => run.firm.fold_all_loop.body plan store1 r without
      iter1 state1)
    (iter, state)

/-- [seed_engine::run::firm::fold_all]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.fold_all
  (state : run.firm.State) (plan : program.Plan) (store1 : store.Store)
  (r : Std.Usize) (without : Std.U64) :
  Result (Bool × run.firm.State)
  := do
  let i := alloc.vec.Vec.len state.spreads
  run.firm.fold_all_loop { start := 0#usize, «end» := i } state plan store1 r
    without

/-- [seed_engine::run::firm::apart]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.apart_loop.body
  (check1 : Std.Usize)
  (all : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (found : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (left : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)) :
  Result (ControlFlow ((alloc.vec.Vec (Std.Usize × Std.Usize ×
    check.slots.Spread)) × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    check.slots.Spread)) × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    check.slots.Spread))) ((alloc.vec.Vec (Std.Usize × Std.Usize ×
    check.slots.Spread)) × (alloc.vec.Vec (Std.Usize × Std.Usize ×
    check.slots.Spread))))
  := do
  let (o, all1) ← alloc.vec.Vec.pop Global all
  match o with
  | none => ok (done (found, left))
  | some one =>
    let (i, _, _) := one
    if i = check1
    then
      let found1 ← alloc.vec.Vec.push found one
      ok (cont (all1, found1, left))
    else let left1 ← alloc.vec.Vec.push left one
         ok (cont (all1, found, left1))

/-- [seed_engine::run::firm::apart]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.apart_loop
  (all : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (check1 : Std.Usize)
  (found : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (left : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)))
  := do
  loop
    (fun (all1, found1, left1) => run.firm.apart_loop.body check1 all1 found1
      left1)
    (all, found, left)

/-- [seed_engine::run::firm::apart]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.apart
  (all : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (check1 : Std.Usize) :
  Result ((alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)) ×
    (alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread)))
  := do
  let i := alloc.vec.Vec.len all
  let found :=
    alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize × check.slots.Spread) i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
  let s1 ← lift (core.slice.Slice.reverse s)
  let all1 := deref_mut_back s1
  run.firm.apart_loop all1 check1 found (alloc.vec.Vec.new (Std.Usize ×
    Std.Usize × check.slots.Spread))

/-- [seed_engine::run::firm::shares]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.shares
  (load : program.firm.Load) («class» : firm.pads.Class) (l : Std.Usize) :
  Result Bool
  := do
  let b ← firm.pads.Class.Insts.CoreCmpPartialEqClass.eq load.ask.class «class»
  if b
  then let i ← load.senders >>> l
       let i1 ← lift (i &&& 1#u32)
       ok (i1 = 1#u32)
  else ok false

/-- [seed_engine::run::firm::pad_count]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.pad_count_loop.body
  (loads : Slice program.firm.Load) (parts : Slice (Option terms.Part))
  («class» : firm.pads.Class) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ← Slice.index_usize parts i
    let b := core.option.Option.is_some o1
    if b
    then
      let l1 ← Slice.index_usize loads i
      let b1 ← run.firm.shares l1 «class» l
      if b1
      then
        let l2 ← Slice.index_usize loads i
        let out1 ← out + l2.ask.count
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [seed_engine::run::firm::pad_count]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.pad_count_loop
  (iter : core.ops.range.Range Std.Usize) (loads : Slice program.firm.Load)
  (parts : Slice (Option terms.Part)) («class» : firm.pads.Class)
  (l : Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => run.firm.pad_count_loop.body loads parts «class» l
      iter1 out1)
    (iter, out)

/-- [seed_engine::run::firm::pad_count]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.pad_count
  (loads : Slice program.firm.Load) (parts : Slice (Option terms.Part))
  («class» : firm.pads.Class) (l : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len loads
  run.firm.pad_count_loop { start := 0#usize, «end» := i } loads parts «class»
    l 0#usize

/-- [seed_engine::run::firm::pad_load]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.pad_load
  (load : program.firm.Load) (part : Option terms.Part)
  (pads1 : ((Slice Std.U8) × (Slice Std.U32))) («at» : Std.Usize) (add : Bool)
  :
  Result (Std.Usize × (Option terms.Part))
  := do
  match part with
  | none => ok (0#usize, none)
  | some part1 =>
    let b ← program.Ring.whole load.ring
    let part2 ← run.firm.add_pad part1 b pads1 «at» add
    ok (load.ask.count, some part2)

/-- [seed_engine::run::firm::pad_toward]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.pad_toward_loop.body
  (loads : Slice program.firm.Load) («class» : firm.pads.Class)
  (me : Std.Usize) (l : Std.Usize) (bytes : Slice Std.U8)
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Option terms.Part)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    terms.Part)) × Std.Usize) (Slice (Option terms.Part)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let l1 ← Slice.index_usize loads i
    let b ← run.firm.shares l1 «class» l
    if b
    then
      let l2 ← Slice.index_usize loads i
      let (o1, index_mut_back) ← Slice.index_mut_usize parts i
      let (i1, o2) ← run.firm.pad_load l2 o1 (bytes, values) «at» (me < l)
      let at1 ← «at» + i1
      let s := index_mut_back o2
      ok (cont (iter1, s, at1))
    else ok (cont (iter1, parts, «at»))

/-- [seed_engine::run::firm::pad_toward]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.pad_toward_loop
  (iter : core.ops.range.Range Std.Usize) (loads : Slice program.firm.Load)
  (parts : Slice (Option terms.Part)) («class» : firm.pads.Class)
  (me : Std.Usize) (l : Std.Usize) (bytes : Slice Std.U8)
  (values : Slice Std.U32) («at» : Std.Usize) :
  Result (Slice (Option terms.Part))
  := do
  loop
    (fun (iter1, parts1, at1) => run.firm.pad_toward_loop.body loads «class» me
      l bytes values iter1 parts1 at1)
    (iter, parts, «at»)

/-- [seed_engine::run::firm::pad_toward]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.pad_toward
  (loads : Slice program.firm.Load) (parts : Slice (Option terms.Part))
  (t : (firm.pads.Class × Std.Usize × Std.Usize))
  (p : ((Slice Std.U8) × (Slice Std.U32))) :
  Result (Slice (Option terms.Part))
  := do
  let (bytes, values) := p
  let («class», me, l) := t
  let i := Slice.len loads
  run.firm.pad_toward_loop { start := 0#usize, «end» := i } loads parts «class»
    me l bytes values 0#usize

/-- [seed_engine::run::firm::pad_these]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.pad_these_loop0.body
  (label : firm.pads.Label) (me : Std.Usize) (these : Slice Std.Usize)
  (loads : Slice program.firm.Load) (parts : Slice (Option terms.Part))
  (crew : firm.crew.Crew) (iter : core.ops.range.Range Std.Usize)
  (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (sets : Array Std.U32 4#usize) (most : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize) × (Array Std.U32 4#usize) × Std.Usize) ((Array (Array
    Std.U8 32#usize) 4#usize) × (Array Std.U32 4#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys1, sets, most))
  | some k1 =>
    let i ← Slice.index_usize these k1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) crew.pairs i
    let i1 ← 1#u32 <<< me
    let i2 ← Slice.index_usize these k1
    let i3 ← 1#u32 <<< i2
    let i4 ← lift (i1 ||| i3)
    let (_, index_mut_back) ← Array.index_mut_usize keys1 k1
    let (_, index_mut_back1) ← Array.index_mut_usize sets k1
    let i5 ← Slice.index_usize these k1
    let count ← run.firm.pad_count loads parts label.class i5
    if count > most
    then
      let a1 := index_mut_back1 i4
      let a2 := index_mut_back a
      ok (cont (iter1, a2, a1, count))
    else
      let a1 := index_mut_back1 i4
      let a2 := index_mut_back a
      ok (cont (iter1, a2, a1, most))

/-- [seed_engine::run::firm::pad_these]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.pad_these_loop0
  (label : firm.pads.Label) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (these : Slice Std.Usize)
  (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (loads : Slice program.firm.Load) (parts : Slice (Option terms.Part))
  (crew : firm.crew.Crew) (sets : Array Std.U32 4#usize) (most : Std.Usize) :
  Result ((Array (Array Std.U8 32#usize) 4#usize) × (Array Std.U32 4#usize) ×
    Std.Usize)
  := do
  loop
    (fun (iter1, keys2, sets1, most1) => run.firm.pad_these_loop0.body label me
      these loads parts crew iter1 keys2 sets1 most1)
    (iter, keys1, sets, most)

/-- [seed_engine::run::firm::pad_these]: loop body 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.pad_these_loop1.body
  (label : firm.pads.Label) (me : Std.Usize) (these : Slice Std.Usize)
  (loads : Slice program.firm.Load)
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (values : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (parts : Slice (Option terms.Part)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    terms.Part))) (Slice (Option terms.Part)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some k1 =>
    let b ←
      firm.pads.Class.Insts.CoreCmpPartialEqClass.eq label.class
        firm.pads.Class.Bits
    if b
    then
      let i ← Slice.index_usize these k1
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) bytes k1
      let s := alloc.vec.Vec.deref v
      let s1 ← lift (Array.to_slice (Std.Array.empty Std.U32))
      let parts1 ← run.firm.pad_toward loads parts (label.class, me, i) (s, s1)
      ok (cont (iter1, parts1))
    else
      let i ← Slice.index_usize these k1
      let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) values k1
      let s1 := alloc.vec.Vec.deref v
      let parts1 ← run.firm.pad_toward loads parts (label.class, me, i) (s, s1)
      ok (cont (iter1, parts1))

/-- [seed_engine::run::firm::pad_these]: loop 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.pad_these_loop1
  (label : firm.pads.Label) (iter : core.ops.range.Range Std.Usize)
  (me : Std.Usize) (these : Slice Std.Usize) (loads : Slice program.firm.Load)
  (parts : Slice (Option terms.Part))
  (bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (values : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (Slice (Option terms.Part))
  := do
  loop
    (fun (iter1, parts1) => run.firm.pad_these_loop1.body label me these loads
      bytes values iter1 parts1)
    (iter, parts)

/-- [seed_engine::run::firm::pad_these]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.pad_these
  (t : (firm.crew.Crew × Std.Usize × firm.pads.Label))
  (these : Slice Std.Usize) (keys1 : Array (Array Std.U8 32#usize) 4#usize)
  (loads : Slice program.firm.Load) (parts : Slice (Option terms.Part)) :
  Result ((Array (Array Std.U8 32#usize) 4#usize) × (Slice (Option
    terms.Part)))
  := do
  let (crew, me, label) := t
  let sets := Array.repeat 4#usize 0#u32
  let i := Slice.len these
  let (keys2, sets1, most) ←
    run.firm.pad_these_loop0 label { start := 0#usize, «end» := i } me these
      keys1 loads parts crew sets 0#usize
  if most > 0#usize
  then
    let i1 := Slice.len these
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U8 32#usize)))
        keys2 { «end» := i1 }
    let i2 := Slice.len these
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) sets1
        { «end» := i2 }
    let (bytes, values) ← firm.pads.streams label s s1 most
    let i3 := Slice.len these
    let parts1 ←
      run.firm.pad_these_loop1 label { start := 0#usize, «end» := i3 } me these
        loads parts bytes values
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) bytes
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) values
    ok (keys2, parts1)
  else ok (keys2, parts)

/-- [seed_engine::run::firm::add_wide]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.add_wide_loop.body
  (y : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) x l
    let i1 ← Slice.index_usize y l
    let i2 ← lift (core.num.U64.wrapping_add i i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) x
        l
    let x1 := index_mut_back i2
    ok (cont (iter1, x1))

/-- [seed_engine::run::firm::add_wide]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.add_wide_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice Std.U64)
  (x : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, x1) => run.firm.add_wide_loop.body y iter1 x1)
    (iter, x)

/-- [seed_engine::run::firm::add_wide]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.add_wide
  (sum : store.Data) (y : Slice Std.U64) : Result store.Data := do
  match sum with
  | store.Data.None => ok store.Data.None
  | store.Data.Words _ => ok sum
  | store.Data.Residues _ => ok sum
  | store.Data.K _ => ok sum
  | store.Data.F _ => ok sum
  | store.Data.Wide x =>
    let i := Slice.len y
    let x1 ← run.firm.add_wide_loop { start := 0#usize, «end» := i } y x
    ok (store.Data.Wide x1)
  | store.Data.L _ => ok sum
  | store.Data.Six _ => ok sum
  | store.Data.P _ => ok sum
  | store.Data.Large _ => ok sum

/-- [seed_engine::run::firm::{seed_engine::run::Run}::state_mut]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.state_mut
  (self : run.Run) : Result (run.firm.State × (run.firm.State → run.Run)) := do
  match self.firm with
  | none => fail panic
  | some state =>
    let back := fun s => { self with firm := (some s) }
    ok (state, back)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::commit]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.commit_loop.body
  (rings : Slice program.Ring) (sums : Slice store.Data)
  (iter : core.ops.range.Range Std.Usize) (entry : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some i =>
    let r ← Slice.index_usize rings i
    let d ← Slice.index_usize sums i
    let entry1 ← firm.tally.put_in entry r d
    ok (cont (iter1, entry1))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::commit]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.commit_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (sums : Slice store.Data) (entry : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, entry1) => run.firm.Run.commit_loop.body rings sums iter1
      entry1)
    (iter, entry)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::commit]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.commit
  (self : run.Run) (name1 : Array Std.U8 64#usize) (number : Std.Usize)
  (rings : Slice program.Ring) (sums : Slice store.Data) :
  Result ((Array Std.U8 64#usize) × run.Run)
  := do
  let i ← program.Ring.elements rings
  let i1 ← i + 40#usize
  let entry := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len sums
  let entry1 ←
    run.firm.Run.commit_loop { start := 0#usize, «end» := i2 } rings sums entry
  let i3 ← firm.rule.SALT
  let b ← run.Run.holds self i3
  let salt ←
    if b
    then do
         let s ← run.firm.Run.state self
         run.firm.State.secret s number
    else ok (Array.repeat 32#usize 0#u8)
  let s ← lift (Array.to_slice salt)
  let entry2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry1 s
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) salt
  let s1 := alloc.vec.Vec.deref entry2
  let a ← firm.tally.commit name1 self.g self.me s1
  let out ← ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
  let (s2, state_mut_back) ← run.firm.Run.state_mut self
  let self1 :=
    state_mut_back
      {
        s2
          with
          pending :=
            (some
              {
                «name» := name1,
                view := self.g,
                entry := entry2,
                root := none,
                revealed := false
              })
      }
  ok (out, self1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::words]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.words_loop.body
  (t : keys.Terms) (first : Std.Usize) (rings : alloc.vec.Vec program.Ring)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (alloc.vec.Vec store.Data))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (d, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) out i
    let (word, d1) := core.mem.replace d store.Data.None
    let i1 ← i - first
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Ring)
        rings i1
    let d2 ← firm.tally.whole t r 1#usize word
    let out1 := index_mut_back d1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) out1 i
    let out2 := index_mut_back1 d2
    ok (cont (iter1, out2))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::words]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.words_loop
  (iter : core.ops.range.Range Std.Usize) (t : keys.Terms) (first : Std.Usize)
  (out : alloc.vec.Vec store.Data) (rings : alloc.vec.Vec program.Ring) :
  Result (alloc.vec.Vec store.Data)
  := do
  loop
    (fun (iter1, out1) => run.firm.Run.words_loop.body t first rings iter1
      out1)
    (iter, out)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::words]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.words
  (self : run.Run) (keys1 : keys.Keys) (r : Std.Usize) :
  Result (alloc.vec.Vec store.Data)
  := do
  let p ← program.firm.Plan.asks self.plan r
  let s ← run.firm.Run.state self
  let (asks, first) := p
  let b ← alloc.vec.Vec.is_empty Global asks
  if b
  then ok (alloc.vec.Vec.new store.Data)
  else
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) s.views 0#usize
    let i ← lift (core.num.Usize.saturating_sub r 1#usize)
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) s.views i
    let label ← firm.words.label a r a1
    let i1 ← firm.rule.WORD_VIEW
    let b1 ← run.Run.holds self i1
    let label1 ←
      if b1
      then ok label
      else
        let a2 := Array.repeat 64#usize 0#u8
        let a3 := Array.repeat 64#usize 0#u8
        firm.words.label a3 r a2
    let s1 := alloc.vec.Vec.deref asks
    let i2 := alloc.vec.Vec.len asks
    let v ← alloc.vec.from_elem core.clone.CloneBool true i2
    let s2 := alloc.vec.Vec.deref v
    let out ←
      firm.words.words keys1 label1 self.plan.parties.preparers s1 s2 self.me
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ program.Ring.K ] : Array
        program.Ring 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let o ← program.firm.Plan.commit_in self.plan r
    let rings ←
      match o with
      | none => ok ret
      | some check1 => program.firm.Plan.rings_of self.plan check1
    let i3 := alloc.vec.Vec.len out
    run.firm.Run.words_loop { start := first, «end» := i3 } self.plan.terms
      first out rings

/-- [seed_engine::run::firm::{seed_engine::run::Run}::begin_firm]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.begin_firm_loop.body
  (v : alloc.vec.Vec program.Node) (iter : core.ops.range.Range Std.Usize)
  (waiting : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (waiting, given))
  | some i =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Node)
        v i
    let b : Bool ←
      match n.op with
      | program.Op.Drawn _ _ => ok false
      | program.Op.Second _ _ => ok false
      | program.Op.Low _ => ok false
      | program.Op.Sum _ _ => ok false
      | program.Op.Given => ok true
      | program.Op.OfSet _ => ok false
      | program.Op.Shown => ok false
      | program.Op.Xor _ _ => ok false
      | program.Op.Not _ => ok false
      | program.Op.And _ _ => ok false
      | program.Op.Flip _ _ => ok false
      | program.Op.Concat _ => ok false
      | program.Op.Pick _ _ => ok false
      | program.Op.Zero => ok false
    if b
    then
      let given1 ← alloc.vec.Vec.push given i
      ok (cont (iter1, waiting, given1))
    else
      let n1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Node) v i
      let b1 : Bool ←
        match n1.op with
        | program.Op.Drawn _ _ => ok true
        | program.Op.Second _ _ => ok false
        | program.Op.Low _ => ok false
        | program.Op.Sum _ _ => ok false
        | program.Op.Given => ok false
        | program.Op.OfSet _ => ok false
        | program.Op.Shown => ok true
        | program.Op.Xor _ _ => ok false
        | program.Op.Not _ => ok false
        | program.Op.And _ _ => ok false
        | program.Op.Flip _ _ => ok false
        | program.Op.Concat _ => ok false
        | program.Op.Pick _ _ => ok false
        | program.Op.Zero => ok false
      if b1
      then ok (cont (iter1, waiting, given))
      else
        let n2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Node) v i
        let (v1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.Usize)) waiting n2.ready
        let v2 ← alloc.vec.Vec.push v1 i
        let waiting1 := index_mut_back v2
        ok (cont (iter1, waiting1, given))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::begin_firm]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.begin_firm_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Node)
  (waiting : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (given : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.Usize)) × (alloc.vec.Vec
    Std.Usize))
  := do
  loop
    (fun (iter1, waiting1, given1) => run.firm.Run.begin_firm_loop.body v iter1
      waiting1 given1)
    (iter, waiting, given)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::begin_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.begin_firm
  (keys1 : keys.Keys) (crew : firm.crew.Crew) (salt : name.Salt)
  (p : (name.Request × (Slice Std.U8))) (p1 : (program.Plan × Std.U64))
  (coins : Array Std.U8 64#usize) :
  Result (core.result.Result (run.Run × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let (request, held) := p
  let (plan, without) := p1
  let r ← name.Request.admits request keys1 salt
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (crew1, same) ←
      if plan.parties.preparers = request.preparers
      then ok (crew, decide (crew.preparers = request.preparers))
      else ok (crew, false)
    let (crew2, same1) ←
      if same
      then
        do
        let b ← firm.crew.Crew.fits crew1 keys1
        if b
        then
          let same2 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              crew1.kid request.kid
          ok (crew1, same2)
        else ok (crew1, false)
      else ok (crew1, false)
    if plan.run
    then ok (core.result.Result.Err Abort.Order)
    else
      let b ← program.firm.Plan.is_firm plan
      if b
      then
        let b1 ← program.covering.Plan.serves plan keys1
        if b1
        then
          if same1
          then
            if request.outsiders != 0#u32
            then ok (core.result.Result.Err Abort.Order)
            else
              let b2 ← firm.tally.Birth.of request held
              let rid ← firm.tally.Birth.rid b2
              let rounds ← program.Plan.impl.rounds plan
              let i ← rounds + 1#usize
              let waiting ←
                alloc.vec.from_elem (core.clone.CloneallocvecVec
                  core.clone.CloneUsize) (alloc.vec.Vec.new Std.Usize) i
              let i1 := alloc.vec.Vec.len plan.nodes
              let (waiting1, given) ←
                run.firm.Run.begin_firm_loop { start := 0#usize, «end» := i1 }
                  plan.nodes waiting (alloc.vec.Vec.new Std.Usize)
              let i2 := alloc.vec.Vec.len plan.nodes
              let v ← run.nothing i2
              let i3 := alloc.vec.Vec.len plan.nodes
              let v1 ← run.nothing i3
              let i4 := alloc.vec.Vec.len plan.publics
              let v2 ← run.nothing i4
              let i5 := alloc.vec.Vec.len plan.steps
              let v3 ← run.nothing i5
              let run1 ←
                run.Run.empty keys1 rid plan
                  {
                    points := v,
                    values := v1,
                    publics := v2,
                    handed := v3,
                    stars :=
                      (alloc.vec.Vec.new
                        ((program.Wire
                        ×
                        program.Wire)
                        ×
                        store.Data))
                  } (alloc.vec.Vec.new Std.U8) without
              let c ← firm.crew.Crew.Insts.CoreCloneClone.clone crew2
              let s ←
                run.firm.State.new (some c) run.firm.Phase.Joining rid coins
              let words ←
                run.firm.Run.words
                  { run1 with waiting := waiting1, given, firm := (some s) }
                  keys1 0#usize
              let d ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  store.Data) words 0#usize
              let sum ← check.slots.sum run1.plan keys1.me store.Data.None d
              let a ← firm.tally.name rid 0#usize firm.tally.JOIN
              let s1 ←
                lift (Array.to_slice (Array.make 1#usize [ program.Ring.K ]))
              let s2 ← lift (Array.to_slice (Array.make 1#usize [ sum ]))
              let (out, run2) ←
                run.firm.Run.commit
                  { run1 with waiting := waiting1, given, firm := (some s) } a
                  firm.tally.JOIN s1 s2
              let s3 ← lift (Array.to_slice out)
              let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
              ok (core.result.Result.Ok (run2, v4))
          else ok (core.result.Result.Err Abort.Order)
        else ok (core.result.Result.Err Abort.Order)
      else ok (core.result.Result.Err Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (run.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort) residual

/-- [seed_engine::run::firm::{seed_engine::run::Run}::start_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.start_firm
  (keys1 : keys.Keys) (crew : firm.crew.Crew) (salt : name.Salt)
  (p : (name.Request × (Slice Std.U8))) (plan : program.Plan)
  (coins : Array Std.U8 64#usize) :
  Result (core.result.Result (run.Run × (alloc.vec.Vec Std.U8)) Abort)
  := do
  run.firm.Run.begin_firm keys1 crew salt p (plan, 0#u64) coins

/-- [seed_engine::run::firm::{seed_engine::run::Run}::opened_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.opened_firm
  (keys1 : keys.Keys) (name1 : Array Std.U8 64#usize)
  (names : Slice (Array Std.U8 64#usize)) (p : (program.Plan × Std.U64))
  (coins : Array Std.U8 64#usize) :
  Result (core.result.Result run.Run Abort)
  := do
  let (plan, without) := p
  let b ← program.firm.Plan.is_firm plan
  if b
  then
    let r ← run.after.Run.opened keys1 name1 names plan without
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ← run.firm.State.new none run.firm.Phase.Working name1 coins
      ok (core.result.Result.Ok { val with firm := (some s) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        run.Run (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Order)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::open_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.open_firm
  (keys1 : keys.Keys) (name1 : Array Std.U8 64#usize)
  (names : Slice (Array Std.U8 64#usize)) (plan : program.Plan)
  (coins : Array Std.U8 64#usize) :
  Result (core.result.Result run.Run Abort)
  := do
  run.firm.Run.opened_firm keys1 name1 names (plan, 0#u64) coins

/-- [seed_engine::run::firm::{seed_engine::run::Run}::close]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.close (self : run.Run) : Result run.Run := do
  let p ← run.firm.Run.phase self
  let b ←
    run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq p run.firm.Phase.Working
  if b
  then
    let i ← firm.rule.AUDIT_LABELS
    let own ← run.Run.holds self i
    let (state, state_mut_back) ← run.firm.Run.state_mut self
    let o ← if own
            then ok none
            else ok state.pending
    let v ← alloc.vec.Vec.clear Global state.spreads
    ok (state_mut_back
      { state with phase := run.firm.Phase.Closed, pending := o, spreads := v })
  else ok self

/-- [seed_engine::run::firm::{seed_engine::run::Run}::views]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.views
  (self : run.Run) : Result (Slice (Array Std.U8 64#usize)) := do
  let s ← run.firm.Run.state self
  ok (alloc.vec.Vec.deref s.views)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::appended]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.appended (self : run.Run) : Result (Slice Std.U8) := do
  let s ← run.firm.Run.state self
  ok (alloc.vec.Vec.deref s.appended)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::has_passed]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.has_passed
  (self : run.Run) (check1 : program.Check) : Result Bool := do
  let s ← run.firm.Run.state self
  let i := alloc.vec.Vec.len s.passed
  if check1 < i
  then
    let s1 ← run.firm.Run.state self
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) 
      s1.passed check1
  else ok false

/-- [seed_engine::run::firm::{seed_engine::run::Run}::sent]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.sent
  (self : run.Run) (r : Std.Usize) : Result (Slice Std.U8) := do
  let s ← run.firm.Run.state self
  let i := alloc.vec.Vec.len s.sent
  if r < i
  then
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) s.sent r
    ok (alloc.vec.Vec.deref v)
  else Shared0Slice.Insts.CoreDefaultDefault.default Std.U8

/-- [seed_engine::run::firm::{seed_engine::run::Run}::reveal]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.reveal
  (self : run.Run) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let (s, state_mut_back) ← run.firm.Run.state_mut self
  match s.pending with
  | none =>
    let self1 := state_mut_back s
    ok (core.result.Result.Err Abort.Order, self1)
  | some p =>
    let b := core.option.Option.is_some p.root
    if b
    then
      if p.revealed
      then
        let self1 := state_mut_back s
        ok (core.result.Result.Err Abort.Order, self1)
      else
        let s1 := alloc.vec.Vec.deref p.entry
        ct.open_slice core.marker.CopyU8 s1
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 p.entry
        let self1 :=
          state_mut_back
            { s with pending := (some { p with revealed := true }) }
        ok (core.result.Result.Ok v, self1)
    else
      let self1 := state_mut_back s
      ok (core.result.Result.Err Abort.Order, self1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::take_root]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.take_root
  (self : run.Run) (root : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let (s, state_mut_back) ← run.firm.Run.state_mut self
  match s.pending with
  | none =>
    let self1 := state_mut_back s
    ok (core.result.Result.Err Abort.Malformed, self1)
  | some p =>
    let i := Slice.len root
    if i = 64#usize
    then
      let b := core.option.Option.is_none p.root
      if b
      then
        let digest := Array.repeat 64#usize 0#u8
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut digest)
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 root
        let digest1 := to_slice_mut_back s2
        let self1 :=
          state_mut_back
            { s with pending := (some { p with root := (some digest1) }) }
        ok (core.result.Result.Ok (), self1)
      else
        let self1 := state_mut_back s
        ok (core.result.Result.Err Abort.Malformed, self1)
    else
      let self1 := state_mut_back s
      ok (core.result.Result.Err Abort.Malformed, self1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::take_list]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.take_list
  (self : run.Run) (rings : Slice program.Ring) (list : Slice Std.U8) :
  Result (Bool × run.Run)
  := do
  let i ← firm.rule.COMMIT
  let bound ← run.Run.holds self i
  let (s, state_mut_back) ← run.firm.Run.state_mut self
  let (o, o1) := core.option.Option.take s.pending
  match o with
  | none =>
    let self1 := state_mut_back { s with pending := o1 }
    ok (false, self1)
  | some p =>
    let all ← program.members self.plan.parties.preparers
    if p.revealed
    then
      let i1 := Slice.len list
      let i2 := alloc.vec.Vec.len p.entry
      let i3 := alloc.vec.Vec.len all
      let i4 ← i3 - 1#usize
      let i5 ← i2 * i4
      if i1 != i5
      then
        let self1 := state_mut_back { s with pending := o1 }
        ok (false, self1)
      else
        let s1 := alloc.vec.Vec.deref all
        let s2 := alloc.vec.Vec.deref p.entry
        let entries ← run.firm.entries s1 self.me s2 list
        let (self1, rooted) ←
          if bound
          then
            do
            let s3 := alloc.vec.Vec.deref entries
            let a ←
              firm.tally.root_of p.name p.view self.plan.parties.preparers s3
            let rooted1 ←
              core.option.Option.Insts.CoreCmpPartialEqOption.eq
                (Array.Insts.CoreCmpPartialEqArray 64#usize
                core.cmp.PartialEqU8) (some a) p.root
            let self2 := state_mut_back { s with pending := o1 }
            ok (self2, rooted1)
          else
            let self2 := state_mut_back { s with pending := o1 }
            ok (self2, true)
        if rooted
        then
          let s3 := alloc.vec.Vec.deref entries
          let r ← firm.tally.cancels rings s3
          match r with
          | core.result.Result.Ok b =>
            if b
            then ok (true, self1)
            else ok (false, self1)
          | core.result.Result.Err _ => ok (false, self1)
        else ok (false, self1)
    else let self1 := state_mut_back { s with pending := o1 }
         ok (false, self1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::tallied]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.tallied
  (self : run.Run) (check1 : Std.Usize) (list : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let v ← program.firm.Plan.rings_of self.plan check1
  let s := alloc.vec.Vec.deref v
  let (listed, self1) ← run.firm.Run.take_list self s list
  let s1 ← program.firm.Plan.tallies self1.plan
  let t ← Slice.index_usize s1 check1
  let b ← run.Run.holds self1 t.rule
  let (state, state_mut_back) ← run.firm.Run.state_mut self1
  let i := alloc.vec.Vec.len state.passed
  let v1 ←
    if i <= check1
    then
      do
      let i1 ← check1 + 1#usize
      alloc.vec.Vec.resize core.clone.CloneBool state.passed i1 false
    else ok state.passed
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) v1
      check1
  let (passes, p, v2) ←
    if listed || (¬ b)
    then
      do
      let (p1, v3) ←
        if self1.plan.run
        then let v4 := index_mut_back true
             ok (state.phase, v4)
        else let v4 := index_mut_back true
             ok (run.firm.Phase.Locked, v4)
      ok (true, p1, v3)
    else let v3 := index_mut_back false
         ok (false, run.firm.Phase.Closed, v3)
  if passes
  then
    let self2 := state_mut_back { state with phase := p, passed := v2 }
    ok (core.result.Result.Ok (), self2)
  else
    let self2 := state_mut_back { state with phase := p, passed := v2 }
    ok (core.result.Result.Err Abort.Test, self2)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::take_tail]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.take_tail
  (self : run.Run) (r : Std.Usize) (tail : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let o ← program.firm.Plan.commit_in self.plan r
  let b := core.option.Option.is_some o
  if b
  then
    let (r1, self1) ← run.firm.Run.take_root self tail
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let o1 ← program.firm.Plan.reveal_in self1.plan r
      match o1 with
      | none => ok (core.result.Result.Ok (), self1)
      | some check1 => run.firm.Run.tallied self1 check1 tail
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self1)
  else
    let o1 ← program.firm.Plan.reveal_in self.plan r
    match o1 with
    | none => ok (core.result.Result.Ok (), self)
    | some check1 => run.firm.Run.tallied self check1 tail

/-- [seed_engine::run::firm::{seed_engine::run::Run}::place_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.place_firm
  (self : run.Run) (place : Std.Usize) (reply : Slice Std.U8)
  («at» : Array Std.Usize 2#usize) (chain : mldsa.keccak.Xof) :
  Result ((core.result.Result Unit Abort) × run.Run × (Array Std.Usize 2#usize)
    × mldsa.keccak.Xof)
  := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let (r, at1, chain1) ← run.Run.read self step reply «at» chain
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (shown, _) := val
    let s ← run.firm.unmask self.store step shown self.plan.run
    match step.public with
    | none =>
      ok (core.result.Result.Ok (), { self with store := s }, at1, chain1)
    | some p =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          store.Data) s.publics p
      let v := index_mut_back shown
      ok (core.result.Result.Ok (),
        { self with store := { s with publics := v } }, at1, chain1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self, at1, chain1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::read_firm]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.read_firm_loop.body
  (reply : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) («at» : Array Std.Usize 2#usize) (chain : mldsa.keccak.Xof)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × (Array
    Std.Usize 2#usize) × mldsa.keccak.Xof) ((core.result.Result Unit Abort) ×
    run.Run × (Array Std.Usize 2#usize) × mldsa.keccak.Xof))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, «at», chain))
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.rounds self.done
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let (r, self1, at1, chain1) ←
      run.firm.Run.place_firm self i1 reply «at» chain
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (cont (iter1, self1, at1, chain1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1, at1, chain1))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::read_firm]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.read_firm_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (reply : Slice Std.U8) («at» : Array Std.Usize 2#usize)
  (chain : mldsa.keccak.Xof) :
  Result ((core.result.Result Unit Abort) × run.Run × (Array Std.Usize 2#usize)
    × mldsa.keccak.Xof)
  := do
  loop
    (fun (iter1, self1, at1, chain1) => run.firm.Run.read_firm_loop.body reply
      iter1 self1 at1 chain1)
    (iter, self, «at», chain)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::read_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.read_firm
  (self : run.Run) (reply : Slice Std.U8) («at» : Array Std.Usize 2#usize)
  (chain : mldsa.keccak.Xof) :
  Result ((core.result.Result Unit Abort) × run.Run × (Array Std.Usize 2#usize)
    × mldsa.keccak.Xof)
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.rounds self.done
  let i := alloc.vec.Vec.len v
  run.firm.Run.read_firm_loop { start := 0#usize, «end» := i } self reply «at»
    chain

/-- [seed_engine::run::firm::{seed_engine::run::Run}::taken_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.taken_firm
  (self : run.Run) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let r ← self.done + 1#usize
  let b ←
    core.cmp.PartialEq.ne.trait_default run.Stage.Insts.CoreCmpPartialEqStage
      self.stage run.Stage.Sent
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let i := Slice.len reply
    let i1 ← program.Plan.replied self.plan r self.me
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed, self)
    else
      let «at» := Array.repeat 2#usize 0#usize
      let chain ← hash.chain r self.g
      let (r1, self1, at1, chain1) ←
        run.firm.Run.read_firm self reply «at» chain
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let more ← program.firm.Plan.appended self1.plan r
        let (self2, at2, chain2) ←
          if more > 0#usize
          then
            do
            let i2 ← Array.index_usize at1 0#usize
            let i3 ← Array.index_usize at1 0#usize
            let i4 ← i3 + more
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
                { start := i2, «end» := i4 }
            let chain3 ← mldsa.keccak.Xof.absorb chain1 s
            let i5 ← Array.index_usize at1 0#usize
            let i6 ← Array.index_usize at1 0#usize
            let i7 ← i6 + more
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
                { start := i5, «end» := i7 }
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
            let (s2, state_mut_back) ← run.firm.Run.state_mut self1
            let i8 ← Array.index_usize at1 0#usize
            let i9 ← i8 + more
            let a ← Array.update at1 0#usize i9
            let self3 := state_mut_back { s2 with appended := v }
            ok (self3, a, chain3)
          else ok (self1, at1, chain1)
        let (g, _) ← hash.close chain2
        let (s, state_mut_back) ←
          run.firm.Run.state_mut
            { self2 with g, stage := run.Stage.Ready, done := r }
        let v ← alloc.vec.Vec.push s.views g
        let self3 := state_mut_back { s with views := v }
        let (o, o1) ←
          match self3.plan.link with
          | none => ok (none, self3.link)
          | some link1 =>
            do
            let (l, o2) ←
              match self3.link with
              | none => ok (link1, none)
              | some state =>
                do
                let i2 ← link1.after + 1#usize
                let s1 ←
                  if r = i2
                  then link.State.weigh state self3.plan self3.rid self3.store
                  else ok state
                ok (link1, some s1)
            ok (some l, o2)
        let i2 ← Array.index_usize at2 0#usize
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
            { start := i2 }
        let (r2, self4) ←
          run.firm.Run.take_tail
            { self3 with plan := { self3.plan with link := o }, link := o1 } r
            s1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          match self4.firm with
          | none => ok (core.result.Result.Err Abort.Order, self4)
          | some state =>
            let (b1, state1) ←
              run.firm.fold_all state self4.plan self4.store r self4.without
            if b1
            then
              ok (core.result.Result.Ok (),
                { self4 with firm := (some state1) })
            else
              ok (core.result.Result.Err Abort.Test,
                { self4 with firm := (some state1) })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame Abort) residual
          ok (r3, self4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r2, self1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::joining]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.joining
  (self : run.Run) (keys1 : keys.Keys) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let s ← run.firm.Run.sent self 0#usize
  let b ← core.slice.Slice.is_empty s
  if b
  then run.firm.Run.take_root self reply
  else
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ program.Ring.K ]))
    let (b1, self1) ← run.firm.Run.take_list self s1 reply
    if b1
    then
      let s2 ←
        draw.draw keys1 self1.plan program.Use.Source self1.rid self1.store
      let s3 ← draw.draw keys1 self1.plan program.Use.Mask self1.rid s2
      let b2 := core.option.Option.is_some self1.plan.link
      let (s4, o) ←
        if b2
        then
          do
          let (s5, s6) ← link.State.start self1.plan self1.me s3 self1.without
          ok (s6, some s5)
        else ok (s3, self1.link)
      let s5 ← run.firm.Run.state { self1 with store := s4, link := o }
      let i ← firm.tally.JOIN + 1#usize
      let a ← run.firm.State.secret s5 i
      let s6 ← lift (Array.to_slice a)
      let a1 ← firm.tally.lock self1.rid self1.me s6
      let note ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
      let i1 ← 1#u32 <<< self1.me
      let i2 ← i1 - 1#u32
      let i3 ← lift (self1.plan.parties.preparers &&& i2)
      let i4 ← core.num.U32.count_ones i3
      let rank ← lift (UScalar.cast .Usize i4)
      let s7 ← lift (Array.to_slice note)
      let r ← store.Data.decode program.Ring.Bit 512#usize s7
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s8 ← program.firm.Plan.locks self1.plan
        let p ← Slice.index_usize s8 rank
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            store.Data) s4.handed p
        let v := index_mut_back val
        let (s9, state_mut_back) ←
          run.firm.Run.state_mut
            { self1 with store := { s4 with handed := v }, link := o }
        let self2 := state_mut_back { s9 with phase := run.firm.Phase.Working }
        ok (core.result.Result.Ok (), { self2 with stage := run.Stage.Ready })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, { self1 with store := s4, link := o })
    else
      let (s2, state_mut_back) ← run.firm.Run.state_mut self1
      let self2 := state_mut_back { s2 with phase := run.firm.Phase.Apart }
      ok (core.result.Result.Err Abort.Test, self2)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::take_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.take_firm
  (self : run.Run) (keys1 : keys.Keys) (reply : Slice Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run)
  := do
  let phase ← run.firm.Run.phase self
  let b ← run.Run.fits self keys1
  if b
  then
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        run.firm.Phase.Insts.CoreCmpPartialEqPhase phase run.firm.Phase.Joining
    if b1
    then
      let b2 ←
        core.cmp.PartialEq.ne.trait_default
          run.firm.Phase.Insts.CoreCmpPartialEqPhase phase
          run.firm.Phase.Working
      if b2
      then ok (core.result.Result.Err Abort.Order, self)
      else
        let b3 ←
          run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
            run.firm.Phase.Joining
        let (self1, result) ←
          if b3
          then
            do
            let (result1, self2) ← run.firm.Run.joining self keys1 reply
            ok (self2, result1)
          else
            do
            let (result1, self2) ← run.firm.Run.taken_firm self reply
            ok (self2, result1)
        let s ← run.firm.Run.state self1
        let b4 ← run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq s.phase phase
        if b4
        then run.Run.ends self1 result
        else ok (result, self1)
    else
      let b2 ←
        run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
          run.firm.Phase.Joining
      let (self1, result) ←
        if b2
        then
          do
          let (result1, self2) ← run.firm.Run.joining self keys1 reply
          ok (self2, result1)
        else
          do
          let (result1, self2) ← run.firm.Run.taken_firm self reply
          ok (self2, result1)
      let s ← run.firm.Run.state self1
      let b3 ← run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq s.phase phase
      if b3
      then run.Run.ends self1 result
      else ok (result, self1)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::hide]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.hide
  (self : run.Run) (r : Std.Usize) (load : program.firm.Load)
  (words : Slice store.Data) (sum : store.Data) :
  Result store.Data
  := do
  match load.word with
  | none =>
    let s ← run.firm.Run.state self
    let i ← rule.COVERS
    let b ← run.Run.holds self i
    match s.crew with
    | none => ok sum
    | some crew =>
      if b
      then
        bundle.firm.cover self.plan.terms crew self.me
          {
            setup := self.setup,
            round := r,
            view := self.g,
            «class» := load.ask.class
          } load sum
      else ok sum
  | some word =>
    let plain : Bool ←
      match load.carry with
      | program.firm.Carry.Packed _ => ok false
      | program.firm.Carry.Plain _ => ok true
      | program.firm.Carry.Bare _ => ok false
      | program.firm.Carry.List _ => ok false
    let a ←
      if plain
      then
        bundle.firm.weight self.plan.terms load.ask.class load.senders 
          self.me 0#usize
      else ok 1#u32
    let d ← Slice.index_usize words word
    bundle.firm.add_scaled self.plan.terms load.ask.class sum d a

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_term]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.put_term
  (self : run.Run) (r : Std.Usize) (load : program.firm.Load)
  (words : Slice store.Data) (cover : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let sum ← bundle.firm.term self.plan self.store load self.me
  let b ←
    core.cmp.PartialEq.ne.trait_default
      firm.pads.Class.Insts.CoreCmpPartialEqClass load.ask.class
      firm.pads.Class.Wide
  let (o, sum1) ←
    if b
    then
      do
      let sum2 ← run.firm.Run.hide self r load words sum
      ok (load.word, sum2)
    else
      match load.word with
      | none => do
                let sum2 ← run.firm.add_wide sum cover
                ok (none, sum2)
      | some word =>
        do
        let d ← Slice.index_usize words word
        let s ← store.Data.wide d
        let sum2 ← run.firm.add_wide sum s
        ok (load.word, sum2)
  bundle.firm.put self.plan.terms { load with word := o } sum1 out

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_own]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.put_own
  (self : run.Run) («at» : Std.Usize) (ring : program.Ring)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run × (alloc.vec.Vec Std.U8))
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps «at»
  let note : Bool ←
    match s.kind with
    | program.Kind.Input _ => ok false
    | program.Kind.Note _ => ok true
    | program.Kind.Kept => ok false
    | program.Kind.Open => ok false
    | program.Kind.Loose _ => ok false
    | program.Kind.Sum => ok false
    | program.Kind.Cut _ => ok false
  if note
  then
    let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.Bit
    if b
    then
      let d ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
          self.store.handed «at»
      let s1 ← store.Data.words d
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) self.plan.steps «at»
      let out1 ← wire.put_bits out s1 s2.count
      ok (core.result.Result.Ok (), self, out1)
    else
      let (r, self1) ← run.Run.part self «at»
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Step) self1.plan.steps «at»
        let out1 ← run.put out val ring s1.count
        ok (core.result.Result.Ok (), self1, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Abort) residual
        ok (r1, self1, out)
  else
    let (r, self1) ← run.Run.part self «at»
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) self1.plan.steps «at»
      let out1 ← run.put out val ring s1.count
      ok (core.result.Result.Ok (), self1, out1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r1, self1, out)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_list]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.put_list
  (self : run.Run) («at» : Std.Usize) (ring : program.Ring)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run × (alloc.vec.Vec Std.U8))
  := do
  let «from» := alloc.vec.Vec.len out
  let (r, self1, out1) ← run.firm.Run.put_own self «at» ring out
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «from» }
    ct.open_slice core.marker.CopyU8 s
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «from» }
    let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self1.lists s1
    ok (core.result.Result.Ok (), { self1 with lists := v }, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self1, out1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::add_words]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.add_words
  (self : run.Run) (load : program.firm.Load) (part : terms.Part)
  (words : store.Data) :
  Result (run.Run × terms.Part)
  := do
  let (weight, self1) ← run.Run.weight self load.senders 0#usize
  let (self2, count) ←
    match load.carry with
    | program.firm.Carry.Packed _ => ok (self1, 0#usize)
    | program.firm.Carry.Plain «at» =>
      do
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.Step) self1.plan.steps «at»
      ok (self1, s.count)
    | program.firm.Carry.Bare _ => ok (self1, 0#usize)
    | program.firm.Carry.List _ => ok (self1, 0#usize)
  let whole ← firm.tally.whole self2.plan.terms load.ring count words
  match load.ring with
  | program.Ring.Bit =>
    let p ← terms.weighed program.Ring.Bit whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.Residue =>
    let p ← terms.weighed program.Ring.Residue whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.K =>
    let p ← terms.weighed program.Ring.K whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.F =>
    let p ← terms.weighed program.Ring.F whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.Z _ =>
    let p ← terms.weighed load.ring whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.L n =>
    let s ← store.Data.l whole
    let s1 ← lift (Array.to_slice (Std.Array.empty lam.Lam))
    let s2 := alloc.vec.Vec.deref self2.z
    let l ← lam.Lam.embed s2 weight.ring n
    let p ← terms.weigh_l s s1 l n
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.P =>
    let p ← terms.weighed program.Ring.P whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.Six =>
    let p ← terms.weighed program.Ring.Six whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.Short =>
    let p ← terms.weighed program.Ring.Short whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.P26 =>
    let p ← terms.weighed program.Ring.P26 whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.Large =>
    let p ← terms.weighed program.Ring.Large whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)
  | program.Ring.Large6 =>
    let p ← terms.weighed program.Ring.Large6 whole store.Data.None weight
    let part1 ← terms.Part.join part p
    ok (self2, part1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_load]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.put_load
  (self : run.Run) (p : (Std.Usize × program.firm.Load))
  (part : Option terms.Part) (p1 : ((Slice store.Data) × (Slice Std.U64)))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run × (Option terms.Part) ×
    (alloc.vec.Vec Std.U8))
  := do
  let (r, load) := p
  let (words, cover) := p1
  let i ← load.senders >>> self.me
  let i1 ← lift (i &&& 1#u32)
  if i1 = 0#u32
  then ok (core.result.Result.Ok (), self, part, out)
  else
    match part with
    | none =>
      match load.carry with
      | program.firm.Carry.Packed _ =>
        let out1 ← run.firm.Run.put_term self r load words cover out
        ok (core.result.Result.Ok (), self, none, out1)
      | program.firm.Carry.Plain _ =>
        let out1 ← run.firm.Run.put_term self r load words cover out
        ok (core.result.Result.Ok (), self, none, out1)
      | program.firm.Carry.Bare «at» =>
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Step) self.plan.steps «at»
        let points ← bundle.firm.part self.plan self.store s
        let out1 ← bundle.firm.put self.plan.terms load points out
        ok (core.result.Result.Ok (), self, none, out1)
      | program.firm.Carry.List «at» =>
        let (r1, self1, out1) ← run.firm.Run.put_list self «at» load.ring out
        ok (r1, self1, none, out1)
    | some part1 =>
      match load.carry with
      | program.firm.Carry.Packed _ =>
        let out1 ← run.firm.Run.put_term self r load words cover out
        ok (core.result.Result.Ok (), self, part, out1)
      | program.firm.Carry.Plain «at» =>
        let (self1, part2) ←
          match load.word with
          | none => ok (self, part1)
          | some word =>
            do
            let d ← Slice.index_usize words word
            let d1 ← firm.mirror.copy d
            run.firm.Run.add_words self load part1 d1
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Step) self1.plan.steps «at»
        let out1 ← run.put out part2 load.ring s.count
        ok (core.result.Result.Ok (), self1, some part2, out1)
      | program.firm.Carry.Bare «at» =>
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            program.Step) self.plan.steps «at»
        let points ← bundle.firm.part self.plan self.store s
        let out1 ← bundle.firm.put self.plan.terms load points out
        ok (core.result.Result.Ok (), self, part, out1)
      | program.firm.Carry.List «at» =>
        let (r1, self1, out1) ← run.firm.Run.put_list self «at» load.ring out
        ok (r1, self1, part, out1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_all]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.put_all_loop.body
  (r : Std.Usize) (loads : Slice program.firm.Load) (words : Slice store.Data)
  (covers : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (parts : Slice (Option terms.Part))
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run × (Slice
    (Option terms.Part)) × (alloc.vec.Vec Std.U8)) ((core.result.Result Unit
    Abort) × run.Run × (Slice (Option terms.Part)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, parts, out))
  | some i =>
    let i1 := Slice.len covers
    let cover ←
      if i < i1
      then do
           let d ← Slice.index_usize covers i
           store.Data.wide d
      else ok (Array.to_slice (Std.Array.empty Std.U64))
    let l ← Slice.index_usize loads i
    let (o1, index_mut_back) ← Slice.index_mut_usize parts i
    let (r1, self1, o2, out1) ←
      run.firm.Run.put_load self (r, l) o1 (words, cover) out
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s := index_mut_back o2
      ok (cont (iter1, self1, s, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      let parts1 := index_mut_back o2
      ok (done (r2, self1, parts1, out1))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_all]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.put_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (r : Std.Usize)
  (parts : Slice (Option terms.Part)) (out : alloc.vec.Vec Std.U8)
  (loads : Slice program.firm.Load) (words : Slice store.Data)
  (covers : Slice store.Data) :
  Result ((core.result.Result Unit Abort) × run.Run × (Slice (Option
    terms.Part)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, parts1, out1) => run.firm.Run.put_all_loop.body r loads
      words covers iter1 self1 parts1 out1)
    (iter, self, parts, out)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_all]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.put_all
  (self : run.Run) (p : (Std.Usize × (Slice program.firm.Load)))
  (parts : Slice (Option terms.Part))
  (p1 : ((Slice store.Data) × (Slice store.Data))) (out : alloc.vec.Vec Std.U8)
  :
  Result ((core.result.Result Unit Abort) × run.Run × (Slice (Option
    terms.Part)) × (alloc.vec.Vec Std.U8))
  := do
  let (r, loads) := p
  let (words, covers) := p1
  let i := Slice.len loads
  run.firm.Run.put_all_loop { start := 0#usize, «end» := i } self r parts out
    loads words covers

/-- [seed_engine::run::firm::{seed_engine::run::Run}::plain]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.plain
  (self : run.Run) (load : program.firm.Load) :
  Result ((core.result.Result (Option terms.Part) Abort) × run.Run)
  := do
  let (b, load1, whole) ←
    if self.plan.run
    then
      do
      let whole1 ←
        program.Ring.Insts.CoreCmpPartialEqRing.eq load.ring program.Ring.Bit
      ok (true, load, whole1)
    else ok (false, load, false)
  match load1.carry with
  | program.firm.Carry.Packed _ =>
    ok (core.result.Result.Ok none,
      { self with plan := { self.plan with run := b } })
  | program.firm.Carry.Plain «at» =>
    let i ← load1.senders >>> self.me
    let i1 ← lift (i &&& 1#u32)
    if i1 = 1#u32
    then
      if whole
      then
        ok (core.result.Result.Ok none,
          { self with plan := { self.plan with run := b } })
      else
        let (r, self1) ←
          run.Run.part { self with plan := { self.plan with run := b } } «at»
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (some val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option terms.Part) (core.convert.FromSame Abort) residual
          ok (r1, self1)
    else
      ok (core.result.Result.Ok none,
        { self with plan := { self.plan with run := b } })
  | program.firm.Carry.Bare _ =>
    ok (core.result.Result.Ok none,
      { self with plan := { self.plan with run := b } })
  | program.firm.Carry.List _ =>
    ok (core.result.Result.Ok none,
      { self with plan := { self.plan with run := b } })

/-- [seed_engine::run::firm::{seed_engine::run::Run}::plain_all]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.plain_all_loop.body
  (loads : Slice program.firm.Load) (iter : core.ops.range.Range Std.Usize)
  (self : run.Run) (parts : alloc.vec.Vec (Option terms.Part)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run ×
    (alloc.vec.Vec (Option terms.Part))) ((core.result.Result Unit Abort) ×
    run.Run × (alloc.vec.Vec (Option terms.Part))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self, parts))
  | some i =>
    let l ← Slice.index_usize loads i
    let (r, self1) ← run.firm.Run.plain self l
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let parts1 ← alloc.vec.Vec.push parts val
      ok (cont (iter1, self1, parts1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1, parts))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::plain_all]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.plain_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (loads : Slice program.firm.Load) (parts : alloc.vec.Vec (Option terms.Part))
  :
  Result ((core.result.Result Unit Abort) × run.Run × (alloc.vec.Vec (Option
    terms.Part)))
  := do
  loop
    (fun (iter1, self1, parts1) => run.firm.Run.plain_all_loop.body loads iter1
      self1 parts1)
    (iter, self, parts)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::plain_all]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.plain_all
  (self : run.Run) (loads : Slice program.firm.Load)
  (parts : alloc.vec.Vec (Option terms.Part)) :
  Result ((core.result.Result Unit Abort) × run.Run × (alloc.vec.Vec (Option
    terms.Part)))
  := do
  let i := Slice.len loads
  run.firm.Run.plain_all_loop { start := 0#usize, «end» := i } self loads parts

/-- [seed_engine::run::firm::{seed_engine::run::Run}::covers]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.covers
  (self : run.Run) (r : Std.Usize) (loads : Slice program.firm.Load) :
  Result (alloc.vec.Vec store.Data)
  := do
  let s ← run.firm.Run.state self
  let i ← rule.COVERS
  let b ← run.Run.holds self i
  match s.crew with
  | none => ok (alloc.vec.Vec.new store.Data)
  | some crew =>
    if b
    then
      bundle.firm.wide_covers self.plan crew self.me
        {
          setup := self.setup,
          round := r,
          view := self.g,
          «class» := firm.pads.Class.Wide
        } loads
    else ok (alloc.vec.Vec.new store.Data)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::keep_star]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.keep_star
  (self : run.Run) (place : Std.Usize) : Result run.Run := do
  let step ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
      self.plan.steps place
  let b := core.option.Option.is_some step.packed
  match step.form with
  | none => ok self
  | some form =>
    match step.ring with
    | program.Ring.Bit => ok self
    | program.Ring.Residue => ok self
    | program.Ring.K => ok self
    | program.Ring.F => ok self
    | program.Ring.Z n =>
      if b
      then
        match form.star with
        | none => ok self
        | some p =>
          let (x, s) := p
          let d ← store.Store.point self.store x
          let left ← store.Data.wide d
          let d1 ← store.Store.point self.store s
          let right ← store.Data.wide d1
          let points ← lam.star self.small left right n
          let v ←
            alloc.vec.Vec.push self.store.stars (p, store.Data.Wide points)
          ok { self with store := { self.store with stars := v } }
      else ok self
    | program.Ring.L _ => ok self
    | program.Ring.P => ok self
    | program.Ring.Six => ok self
    | program.Ring.Short => ok self
    | program.Ring.P26 => ok self
    | program.Ring.Large => ok self
    | program.Ring.Large6 => ok self

/-- [seed_engine::run::firm::{seed_engine::run::Run}::masks_stand]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.masks_stand_loop.body
  (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (s : store.Store)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ← r - 1#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v1 i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        v i2
    match step.kind with
    | program.Kind.Input _ => ok (cont (iter1, good))
    | program.Kind.Note _ => ok (cont (iter1, good))
    | program.Kind.Kept =>
      match step.mask with
      | none => ok (cont (iter1, good))
      | some mask =>
        let d ← store.Store.point s mask
        let b ← store.Data.is_some d
        ok (cont (iter1, good && b))
    | program.Kind.Open => ok (cont (iter1, good))
    | program.Kind.Loose _ => ok (cont (iter1, good))
    | program.Kind.Sum => ok (cont (iter1, good))
    | program.Kind.Cut _ => ok (cont (iter1, good))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::masks_stand]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.masks_stand_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec program.Step)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (s : store.Store)
  (r : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => run.firm.Run.masks_stand_loop.body v v1 s r iter1
      good1)
    (iter, good)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::masks_stand]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.masks_stand
  (self : run.Run) (r : Std.Usize) : Result Bool := do
  let i ← r - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.plan.rounds i
  let i1 := alloc.vec.Vec.len v
  run.firm.Run.masks_stand_loop { start := 0#usize, «end» := i1 }
    self.plan.steps self.plan.rounds self.store r true

/-- [seed_engine::run::firm::{seed_engine::run::Run}::pad_all]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.pad_all_loop0.body
  (self : run.Run) (loads : Slice program.firm.Load)
  (parts : Slice (Option terms.Part)) (iter : core.ops.range.Range Std.Usize)
  (others : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done others)
  | some i =>
    let o1 ← Slice.index_usize parts i
    let b := core.option.Option.is_some o1
    if b
    then
      let l ← Slice.index_usize loads i
      let i1 ← 1#u32 <<< self.me
      let i2 ← lift (~~~ i1)
      let i3 ← lift (l.senders &&& i2)
      let others1 ← lift (others ||| i3)
      ok (cont (iter1, others1))
    else ok (cont (iter1, others))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::pad_all]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.pad_all_loop0
  (self : run.Run) (iter : core.ops.range.Range Std.Usize)
  (loads : Slice program.firm.Load) (parts : Slice (Option terms.Part))
  (others : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, others1) => run.firm.Run.pad_all_loop0.body self loads parts
      iter1 others1)
    (iter, others)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::pad_all]: loop body 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.pad_all_loop1.body
  (self : run.Run) (a : Array Std.U8 64#usize) (r : Std.Usize)
  (loads : Slice program.firm.Load) (crew : firm.crew.Crew)
  (others : alloc.vec.Vec Std.Usize) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (parts : Slice (Option terms.Part))
  (keys1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    terms.Part)) × (Array (Array Std.U8 32#usize) 4#usize)) ((Slice (Option
    terms.Part)) × (Array (Array Std.U8 32#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, keys1))
  | some step =>
    let i ← step % 4#usize
    let «class» ←
      Array.index_usize
        (Array.make 4#usize [
          firm.pads.Class.Bits, firm.pads.Class.Long, firm.pads.Class.Short,
          firm.pads.Class.Wide
          ]) i
    let i1 ← step / 4#usize
    let i2 ← lanes.LANES * i1
    let rest ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.Usize) others { start := i2 }
    let i3 := Slice.len rest
    let these ←
      if i3 < lanes.LANES
      then ok rest
      else
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.Usize) rest
          { «end» := lanes.LANES }
    let (keys2, parts1) ←
      run.firm.pad_these (crew, self.me,
        { setup := a, round := r, view, «class» }) these keys1 loads parts
    ok (cont (iter1, parts1, keys2))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::pad_all]: loop 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.pad_all_loop1
  (self : run.Run) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize) (r : Std.Usize) (loads : Slice program.firm.Load)
  (parts : Slice (Option terms.Part)) (crew : firm.crew.Crew)
  (others : alloc.vec.Vec Std.Usize) (view : Array Std.U8 64#usize)
  (keys1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result ((Slice (Option terms.Part)) × (Array (Array Std.U8 32#usize)
    4#usize))
  := do
  loop
    (fun (iter1, parts1, keys2) => run.firm.Run.pad_all_loop1.body self a r
      loads crew others view iter1 parts1 keys2)
    (iter, parts, keys1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::pad_all]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.pad_all
  (self : run.Run) (r : Std.Usize) (loads : Slice program.firm.Load)
  (parts : Slice (Option terms.Part)) :
  Result (Slice (Option terms.Part))
  := do
  let s ← run.firm.Run.state self
  match s.crew with
  | none => ok parts
  | some crew =>
    let i := Slice.len loads
    let others ←
      run.firm.Run.pad_all_loop0 self { start := 0#usize, «end» := i } loads
        parts 0#u32
    let others1 ← program.members others
    let i1 ← rule.ROUND_VIEW
    let b ← run.Run.holds self i1
    let view ← if b
               then ok self.g
               else ok self.rid
    let a := Array.repeat 32#usize 0#u8
    let keys1 := Array.repeat 4#usize a
    let i2 := alloc.vec.Vec.len others1
    let i3 ← core.num.Usize.div_ceil i2 lanes.LANES
    let i4 ← 4#usize * i3
    let (parts1, keys2) ←
      run.firm.Run.pad_all_loop1 self { start := 0#usize, «end» := i4 }
        self.setup r loads parts crew others1 view keys1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) keys2
    ok parts1

/-- [seed_engine::run::firm::{seed_engine::run::Run}::places_firm]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.places_firm_loop.body
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run) run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← r - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.rounds i1
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let self1 ← run.firm.Run.keep_star self i2
    ok (cont (iter1, self1))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::places_firm]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.places_firm_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (r : Std.Usize) :
  Result run.Run
  := do
  loop
    (fun (iter1, self1) => run.firm.Run.places_firm_loop.body r iter1 self1)
    (iter, self)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::places_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.places_firm
  (self : run.Run) (r : Std.Usize) (words : Slice store.Data) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let loads ← program.firm.Plan.loads self.plan r
  let i := alloc.vec.Vec.len loads
  let parts := alloc.vec.Vec.with_capacity (Option terms.Part) i
  let b ← run.firm.Run.masks_stand self r
  if b
  then
    let b1 ← alloc.vec.Vec.is_empty Global self.z
    let v ←
      if b1
      then
        do
        let i1 ← program.firm.Plan.firm_bits self.plan
        if i1 > 0#usize
        then
          let i2 ← program.firm.Plan.firm_bits self.plan
          lam.Lam.powers self.small i2
        else ok self.z
      else ok self.z
    let i1 ← r - 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) self.plan.rounds i1
    let i2 := alloc.vec.Vec.len v1
    let self1 ←
      run.firm.Run.places_firm_loop { start := 0#usize, «end» := i2 }
        { self with z := v } r
    let s := alloc.vec.Vec.deref loads
    let covers ← run.firm.Run.covers self1 r s
    let s1 := alloc.vec.Vec.deref loads
    let (r1, self2, parts1) ← run.firm.Run.plain_all self1 s1 parts
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref loads
      let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut parts1)
      let s4 ← run.firm.Run.pad_all self2 r s2 s3
      let i3 ← program.Plan.sent self2.plan r self2.me
      let out := alloc.vec.Vec.with_capacity Std.U8 i3
      let v2 ← alloc.vec.Vec.clear Global self2.lists
      let s5 := alloc.vec.Vec.deref loads
      let parts2 := deref_mut_back s4
      let (s6, _) ← lift (alloc.vec.Vec.deref_mut parts2)
      let s7 := alloc.vec.Vec.deref covers
      let (r2, self3, _, out1) ←
        run.firm.Run.put_all { self2 with lists := v2 } (r, s5) s6 (words, s7)
          out
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok out1, self3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r3, self3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r2, self2)
  else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::ready_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.ready_firm
  (self : run.Run) : Result ((core.result.Result Unit Abort) × run.Run) := do
  let i ← self.done + 1#usize
  let i1 ← program.Plan.impl.rounds self.plan
  if i > i1
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let b ←
      core.cmp.PartialEq.ne.trait_default run.Stage.Insts.CoreCmpPartialEqStage
        self.stage run.Stage.Prepared
    if b
    then run.Run.prepare self
    else ok (core.result.Result.Ok (), self)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::gap]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.gap
  (self : run.Run) (check1 : Std.Usize) (ring : Std.Usize) :
  Result store.Data
  := do
  let s ← program.firm.Plan.tallies self.plan
  let t ← Slice.index_usize s check1
  let test ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      program.firm.Test) t.tests ring
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq test.ring program.Ring.P26
  let short ← lift (UScalar.cast_fromBool .Usize b)
  let i ← rule.LINK_SUMS
  let i1 ← rule.SHORT_SUMS
  let i2 ← Array.index_usize (Array.make 2#usize [ i, i1 ]) short
  let b1 ← run.Run.holds self i2
  let i3 ← lift (UScalar.cast_fromBool .Usize b1)
  let held ← i3 * self.plan.terms.slots
  match self.link with
  | none => ok store.Data.None
  | some link1 =>
    let b2 ← alloc.vec.Vec.is_empty Global test.gap
    if b2
    then ok store.Data.None
    else link.State.gap link1 self.plan self.store short held

/-- [seed_engine::run::firm::{seed_engine::run::Run}::sums]: loop body 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.sums_loop0_loop0.body
  (self : run.Run) (check1 : Std.Usize) (words : Slice store.Data)
  (found : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (ring : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data)) (run.Run × (alloc.vec.Vec store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let (_, i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × check.slots.Spread)) found i
    if i1 = ring
    then
      let s ← program.firm.Plan.tallies self.plan
      let t ← Slice.index_usize s check1
      let test ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          program.firm.Test) t.tests ring
      let (_, _, s1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
          Std.Usize × check.slots.Spread)) found i
      let d ← run.firm.Run.gap self check1 ring
      let terms1 ←
        check.slots.Spread.terms s1 self.plan test self.store self.me d
      let d1 ← Slice.index_usize words ring
      let d2 ← check.slots.sum self.plan self.me terms1 d1
      let d3 ← run.firm.cut d2 test.ring
      let out1 ← alloc.vec.Vec.push out d3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::sums]: loop 1:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (check1 : Std.Usize)
  (words : Slice store.Data)
  (found : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (out : alloc.vec.Vec store.Data) (ring : Std.Usize) :
  Result (run.Run × (alloc.vec.Vec store.Data))
  := do
  loop
    (fun (iter1, out1) => run.firm.Run.sums_loop0_loop0.body self check1 words
      found ring iter1 out1)
    (iter, out)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::sums]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.sums_loop0.body
  (check1 : Std.Usize) (words : Slice store.Data)
  (found : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (out : alloc.vec.Vec store.Data) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × run.Run ×
    (alloc.vec.Vec store.Data)) ((alloc.vec.Vec store.Data) × run.Run))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some ring =>
    let i := alloc.vec.Vec.len found
    let (self1, out1) ←
      run.firm.Run.sums_loop0_loop0 { start := 0#usize, «end» := i } self
        check1 words found out ring
    ok (cont (iter1, self1, out1))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::sums]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (self : run.Run) (check1 : Std.Usize)
  (words : Slice store.Data)
  (found : alloc.vec.Vec (Std.Usize × Std.Usize × check.slots.Spread))
  (out : alloc.vec.Vec store.Data) :
  Result ((alloc.vec.Vec store.Data) × run.Run)
  := do
  loop
    (fun (iter1, self1, out1) => run.firm.Run.sums_loop0.body check1 words
      found iter1 self1 out1)
    (iter, self, out)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::sums]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.sums
  (self : run.Run) (keys1 : keys.Keys) (check1 : Std.Usize)
  (words : Slice store.Data) :
  Result ((alloc.vec.Vec store.Data) × run.Run)
  := do
  let s ← program.firm.Plan.tallies self.plan
  let c ← Slice.index_usize s check1
  let (b, s1) ←
    if self.plan.run
    then
      do
      let (i, i1) := c.regions
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.names c.name
      let s2 ←
        draw.draw_among keys1 self.plan program.Use.RunBlind (c.name, i, i1) a
          self.store
      ok (true, s2)
    else
      do
      let s2 ← draw.draw keys1 self.plan program.Use.Blind self.rid self.store
      ok (false, s2)
  let (s2, state_mut_back) ←
    run.firm.Run.state_mut
      { self with plan := { self.plan with run := b }, store := s1 }
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.Usize ×
      Std.Usize × check.slots.Spread)) s2.spreads
  let (found, left) ← run.firm.apart v check1
  let self1 := state_mut_back { s2 with spreads := v1 }
  let (s3, state_mut_back1) ← run.firm.Run.state_mut self1
  let i := Slice.len words
  let self2 := state_mut_back1 { s3 with spreads := left }
  run.firm.Run.sums_loop0 { start := 0#usize, «end» := i } self2 check1 words
    found (alloc.vec.Vec.new store.Data)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::put_tail]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.put_tail
  (self : run.Run) (keys1 : keys.Keys) (r : Std.Usize)
  (words : Slice store.Data) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit Abort) × run.Run × (alloc.vec.Vec Std.U8))
  := do
  let o ← program.firm.Plan.commit_in self.plan r
  let (self1, out1) ←
    match o with
    | none => ok (self, out)
    | some check1 =>
      do
      let i := Slice.len words
      let s ← program.firm.Plan.tallies self.plan
      let t ← Slice.index_usize s check1
      let i1 := alloc.vec.Vec.len t.tests
      let first ← i - i1
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice store.Data) words
          { start := first }
      let (sums, self2) ← run.firm.Run.sums self keys1 check1 s1
      let s2 ← program.firm.Plan.tallies self2.plan
      let t1 ← Slice.index_usize s2 check1
      let name1 ← firm.tally.name self2.rid t1.name check1
      let v ← program.firm.Plan.rings_of self2.plan check1
      let s3 := alloc.vec.Vec.deref v
      let s4 := alloc.vec.Vec.deref sums
      let (a, self3) ← run.firm.Run.commit self2 name1 check1 s3 s4
      let s5 ← lift (Array.to_slice a)
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s5
      ok (self3, out2)
  let o1 ← program.firm.Plan.reveal_in self1.plan r
  let b := core.option.Option.is_some o1
  if b
  then
    let (r1, self2) ← run.firm.Run.reveal self1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      ok (core.result.Result.Ok (), self2, out2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, self2, out1)
  else ok (core.result.Result.Ok (), self1, out1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::round_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.round_firm
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let r ← self.done + 1#usize
  let (r1, self1) ← run.firm.Run.ready_firm self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let words ← run.firm.Run.words self1 keys1 r
    let s := alloc.vec.Vec.deref words
    let (r2, self2) ← run.firm.Run.places_firm self1 r s
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref words
      let (r3, self3, val1) ← run.firm.Run.put_tail self2 keys1 r s1 val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref val1
        ct.open_slice core.marker.CopyU8 s2
        let (s3, state_mut_back) ←
          run.firm.Run.state_mut { self3 with stage := run.Stage.Sent }
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 val1
        let v1 ← alloc.vec.Vec.push s3.sent v
        let self4 := state_mut_back { s3 with sent := v1 }
        let o ← program.firm.Plan.reveal_in self4.plan r
        let b := core.option.Option.is_some o
        if b
        then
          let b1 ← program.firm.Plan.is_audit self4.plan
          if b1
          then
            let self5 ← run.firm.Run.close self4
            ok (core.result.Result.Ok val1, self5)
          else ok (core.result.Result.Ok val1, self4)
        else ok (core.result.Result.Ok val1, self4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
        ok (r4, self3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
      ok (r3, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r2, self1)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::send_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.send_firm
  (self : run.Run) (keys1 : keys.Keys) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × run.Run)
  := do
  let phase ← run.firm.Run.phase self
  let b ← run.Run.fits self keys1
  if b
  then
    let b1 ←
      run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase run.firm.Phase.Locked
    if b1
    then
      let b2 ←
        run.Stage.Insts.CoreCmpPartialEqStage.eq self.stage run.Stage.Ready
      if b2
      then
        let s ← run.firm.Run.state { self with stage := run.Stage.Verdict }
        let i ← firm.tally.JOIN + 1#usize
        let a ← run.firm.State.secret s i
        let a1 ←
          ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) a
        let s1 ← lift (Array.to_slice a1)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
        ok (core.result.Result.Ok v, { self with stage := run.Stage.Verdict })
      else
        let b3 ←
          run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
            run.firm.Phase.Joining
        if b3
        then
          let (out, self1) ← run.firm.Run.reveal self
          let self2 ←
            match out with
            | core.result.Result.Ok out1 =>
              do
              let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 out1
              let (s, state_mut_back) ← run.firm.Run.state_mut self1
              let (_, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  (alloc.vec.Vec Std.U8)) s.sent 0#usize
              let v1 := index_mut_back v
              ok (state_mut_back { s with sent := v1 })
            | core.result.Result.Err _ => ok self1
          run.Run.ends self2 out
        else
          let b4 ←
            core.cmp.PartialEq.ne.trait_default
              run.firm.Phase.Insts.CoreCmpPartialEqPhase phase
              run.firm.Phase.Working
          if b4
          then ok (core.result.Result.Err Abort.Order, self)
          else
            let (out, self1) ← run.firm.Run.round_firm self keys1
            run.Run.ends self1 out
    else
      let b2 ←
        run.firm.Phase.Insts.CoreCmpPartialEqPhase.eq phase
          run.firm.Phase.Joining
      if b2
      then
        let (out, self1) ← run.firm.Run.reveal self
        let self2 ←
          match out with
          | core.result.Result.Ok out1 =>
            do
            let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 out1
            let (s, state_mut_back) ← run.firm.Run.state_mut self1
            let (_, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (alloc.vec.Vec Std.U8)) s.sent 0#usize
            let v1 := index_mut_back v
            ok (state_mut_back { s with sent := v1 })
          | core.result.Result.Err _ => ok self1
        run.Run.ends self2 out
      else
        let b3 ←
          core.cmp.PartialEq.ne.trait_default
            run.firm.Phase.Insts.CoreCmpPartialEqPhase phase
            run.firm.Phase.Working
        if b3
        then ok (core.result.Result.Err Abort.Order, self)
        else
          let (out, self1) ← run.firm.Run.round_firm self keys1
          run.Run.ends self1 out
  else ok (core.result.Result.Err Abort.Order, self)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::unlocks]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.unlocks_loop.body
  (self : run.Run) (all : Slice Std.Usize) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Bool)
    Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s ← program.firm.Plan.locks self.plan
    let p ← Slice.index_usize s i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        self.plan.steps p
    let i1 ← Slice.index_usize all i
    match s1.public with
    | none => ok (cont (iter1, «at», good))
    | some note =>
      if i1 != self.me
      then
        let bytes := alloc.vec.Vec.with_capacity Std.U8 64#usize
        let d ← store.Store.public self.store note
        let s2 ← store.Data.words d
        let bytes1 ← wire.put_bits bytes s2 512#usize
        let i2 ← Slice.index_usize all i
        let i3 ← «at» + 32#usize
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
            { start := «at», «end» := i3 }
        let a ← firm.tally.lock self.rid i2 s3
        let b ←
          alloc.vec.Vec.Insts.CoreCmpPartialEqArray.eq Global
            core.cmp.PartialEqU8 bytes1 a
        let at1 ← «at» + 32#usize
        ok (cont (iter1, at1, good && b))
      else ok (cont (iter1, «at», good))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::unlocks]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.unlocks_loop
  (iter : core.ops.range.Range Std.Usize) (self : run.Run)
  (all : Slice Std.Usize) (reply : Slice Std.U8) («at» : Std.Usize)
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, at1, good1) => run.firm.Run.unlocks_loop.body self all reply
      iter1 at1 good1)
    (iter, «at», good)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::unlocks]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.unlocks
  (self : run.Run) (all : Slice Std.Usize) (reply : Slice Std.U8) :
  Result Bool
  := do
  let i := Slice.len all
  run.firm.Run.unlocks_loop { start := 0#usize, «end» := i } self all reply
    0#usize true

/-- [seed_engine::run::firm::{seed_engine::run::Run}::release]: loop body 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop_body]
def _root_.seed_engine.run.firm.Run.release_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × store.Store)
    store.Store)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) s.points i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        store.Data) s.values i
    let v := index_mut_back1 store.Data.None
    let v1 := index_mut_back store.Data.None
    ok (cont (iter1, { s with points := v1, values := v }))

/-- [seed_engine::run::firm::{seed_engine::run::Run}::release]: loop 0:
    Source: 'seed-engine/src/run/firm.rs' -/
@[rust_loop]
def _root_.seed_engine.run.firm.Run.release_loop
  (iter : core.ops.range.Range Std.Usize) (s : store.Store) :
  Result store.Store
  := do
  loop
    (fun (iter1, s1) => run.firm.Run.release_loop.body iter1 s1)
    (iter, s)

/-- [seed_engine::run::firm::{seed_engine::run::Run}::release]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.release (self : run.Run) : Result run.Run := do
  let i := alloc.vec.Vec.len self.plan.nodes
  let s ←
    run.firm.Run.release_loop { start := self.plan.own_wires, «end» := i }
      self.store
  let (s1, state_mut_back) ← run.firm.Run.state_mut { self with store := s }
  let self1 := state_mut_back { s1 with phase := run.firm.Phase.Ready }
  let (s2, state_mut_back1) ←
    run.firm.Run.state_mut
      { self1 with stage := run.Stage.Passed, link := none }
  ok (state_mut_back1 { s2 with crew := none })

/-- [seed_engine::run::firm::{seed_engine::run::Run}::finish_firm]:
    Source: 'seed-engine/src/run/firm.rs' -/
def _root_.seed_engine.run.firm.Run.finish_firm
  (self : run.Run) (reply : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 64#usize) Abort) × run.Run)
  := do
  let all ← program.members self.plan.parties.preparers
  let p ← run.firm.Run.phase self
  let b ←
    core.cmp.PartialEq.ne.trait_default
      run.firm.Phase.Insts.CoreCmpPartialEqPhase p run.firm.Phase.Locked
  if b
  then ok (core.result.Result.Err Abort.Order, self)
  else
    let b1 ←
      core.cmp.PartialEq.ne.trait_default run.Stage.Insts.CoreCmpPartialEqStage
        self.stage run.Stage.Verdict
    if b1
    then ok (core.result.Result.Err Abort.Order, self)
    else
      let i := Slice.len reply
      let i1 := alloc.vec.Vec.len all
      let i2 ← i1 - 1#usize
      let i3 ← 32#usize * i2
      if i != i3
      then ok (core.result.Result.Err Abort.Malformed, self)
      else
        let s := alloc.vec.Vec.deref all
        let b2 ← run.firm.Run.unlocks self s reply
        if b2
        then
          let self1 ← run.firm.Run.release self
          ok (core.result.Result.Ok self1.g, self1)
        else
          let i4 ← firm.rule.LOCK
          let b3 ← run.Run.holds self i4
          if b3
          then ok (core.result.Result.Err Abort.Test, self)
          else
            let self1 ← run.firm.Run.release self
            ok (core.result.Result.Ok self1.g, self1)

end seed_engine
