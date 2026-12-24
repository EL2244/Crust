-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::prove::BITS]
    Source: 'seed-engine/src/check/prove.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.prove.BITS : Std.Usize := 32#usize

/-- [seed_engine::check::prove::{impl core::default::Default for seed_engine::check::prove::Rows<T>}::default]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Rows.Insts.CoreDefaultDefault.default
  {T : Type} (coredefaultDefaultInst : core.default.Default T)
  (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) :
  Result (check.prove.Rows T)
  := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default T
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.Usize
  let v2 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default T
  let v3 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default T
  let v4 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize)
  ok { lin := v, ends := v1, left := v2, right := v3, inputs := v4 }

/-- Trait implementation: [seed_engine::check::prove::{impl core::default::Default for seed_engine::check::prove::Rows<T>}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Rows.Insts.CoreDefaultDefault {T : Type}
  (coredefaultDefaultInst : core.default.Default T) (zeroizeDefaultIsZeroesInst
  : zeroize.DefaultIsZeroes T) : core.default.Default (check.prove.Rows T) := {
  default := check.prove.Rows.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst zeroizeDefaultIsZeroesInst
}

/-- [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Rows<T>}::drop]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Rows.Insts.CoreOpsDropDrop.drop
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (self : check.prove.Rows T) :
  Result (check.prove.Rows T)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      zeroizeDefaultIsZeroesInst) self.lin
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      zeroizeDefaultIsZeroesInst) self.left
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      zeroizeDefaultIsZeroesInst) self.right
  ok { self with lin := v, left := v1, right := v2 }

/-- Trait implementation: [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Rows<T>}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Rows.Insts.CoreOpsDropDrop {T : Type}
  (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) : core.ops.drop.Drop
  (check.prove.Rows T) := {
  drop := check.prove.Rows.Insts.CoreOpsDropDrop.drop
    zeroizeDefaultIsZeroesInst
}

/-- [seed_engine::check::prove::push]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.push
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (v : alloc.vec.Vec T) (x : T) :
  Result (alloc.vec.Vec T)
  := do
  let i := alloc.vec.Vec.len v
  let more ← i + 64#usize
  let i1 ← more - 1#usize
  let i2 ← lift (more &&& i1)
  let v1 ←
    if i2 = 0#usize
    then
      do
      let i3 := alloc.vec.Vec.len v
      let i4 ← i3 + more
      let wider := alloc.vec.Vec.with_capacity T i4
      let s := alloc.vec.Vec.deref v
      let wider1 ←
        alloc.vec.Vec.extend_from_slice
          zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst wider s
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          zeroizeDefaultIsZeroesInst) v
      ok wider1
    else ok v
  alloc.vec.Vec.push v1 x

/-- [seed_engine::check::prove::{seed_engine::check::prove::Rows<T>}::product]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Rows.product
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (self : check.prove.Rows T) (left : T) (right : T) :
  Result (Std.Usize × (check.prove.Rows T))
  := do
  let v ← check.prove.push zeroizeDefaultIsZeroesInst self.left left
  let v1 ← check.prove.push zeroizeDefaultIsZeroesInst self.right right
  let i := alloc.vec.Vec.len v
  let i1 ← i - 1#usize
  ok (i1, { self with left := v, right := v1 })

/-- [seed_engine::check::prove::{seed_engine::check::prove::Rows<T>}::row]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Rows.row
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (self : check.prove.Rows T) (lin : T) :
  Result (Std.Usize × (check.prove.Rows T))
  := do
  let v ← check.prove.push zeroizeDefaultIsZeroesInst self.lin lin
  let i := alloc.vec.Vec.len self.left
  let v1 ← alloc.vec.Vec.push self.ends i
  let i1 := alloc.vec.Vec.len v
  let i2 ← i1 - 1#usize
  ok (i2, { self with lin := v, ends := v1 })

/-- [seed_engine::check::prove::{seed_engine::check::prove::Rows<T>}::input]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Rows.input
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (self : check.prove.Rows T) (row : Std.Usize) (product : Std.Usize) :
  Result (check.prove.Rows T)
  := do
  let v ← alloc.vec.Vec.push self.inputs (row, product)
  ok { self with inputs := v }

/-- [seed_engine::check::prove::value]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.value
  {T : Type} (BigInst : check.Big T) (r : check.prove.Rows T) (i : Std.Usize) :
  Result T
  := do
  let (r1, «from») ←
    if i = 0#usize
    then ok (r, 0#usize)
    else
      do
      let i1 ← i - 1#usize
      let from1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          r.ends i1
      ok (r, from1)
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      r1.ends i
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) 
      r1.left { start := «from», «end» := i1 }
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      r1.ends i
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) 
      r1.right { start := «from», «end» := i2 }
  let t ← BigInst.WholeInst.dot s s1
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) r1.lin i
  BigInst.WholeInst.plus t t1

/-- [seed_engine::check::prove::add]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.add_loop0.body
  {T : Type} (BigInst : check.Big T) (b : check.prove.Rows T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    ((alloc.vec.Vec T) × (check.prove.Rows T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, b))
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) b.lin i
    let t2 ← BigInst.WholeInst.plus t t1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i
    let v1 := index_mut_back t2
    ok (cont (iter1, v1))

/-- [seed_engine::check::prove::add]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.add_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec T) (b : check.prove.Rows T) :
  Result ((alloc.vec.Vec T) × (check.prove.Rows T))
  := do
  loop
    (fun (iter1, v1) => check.prove.add_loop0.body BigInst b iter1 v1)
    (iter, v)

/-- [seed_engine::check::prove::add]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.add_loop1.body
  {T : Type} (BigInst : check.Big T) (b : check.prove.Rows T)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec T)
  (v1 : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) ((alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) b.left i
    let t2 ← BigInst.WholeInst.plus t t1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i
    let t3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v1 i
    let t4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) b.right i
    let t5 ← BigInst.WholeInst.plus t3 t4
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v1 i
    let v2 := index_mut_back1 t5
    let v3 := index_mut_back t2
    ok (cont (iter1, v3, v2))

/-- [seed_engine::check::prove::add]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.add_loop1
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec T) (v1 : alloc.vec.Vec T) (b : check.prove.Rows T) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, v2, v3) => check.prove.add_loop1.body BigInst b iter1 v2 v3)
    (iter, v, v1)

/-- [seed_engine::check::prove::add]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.add
  {T : Type} (BigInst : check.Big T) (a : check.prove.Rows T)
  (b : check.prove.Rows T) :
  Result (check.prove.Rows T)
  := do
  let i := alloc.vec.Vec.len a.lin
  let (v, b1) ←
    check.prove.add_loop0 BigInst { start := 0#usize, «end» := i } a.lin b
  let i1 := alloc.vec.Vec.len a.left
  let (v1, v2) ←
    check.prove.add_loop1 BigInst { start := 0#usize, «end» := i1 } a.left
      a.right b1
  ok { a with lin := v, left := v1, right := v2 }

/-- [seed_engine::check::prove::inner]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.inner_loop.body
  {T : Type} (BigInst : check.Big T) (v : alloc.vec.Vec T)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec T) (v3 : alloc.vec.Vec T)
  (v4 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k1 =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v4 k1
    let t ←
      check.prove.value BigInst
        { lin := v, ends := v1, left := v2, right := v3, inputs := v4 } i
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::inner]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.inner_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec T) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec T)
  (v3 : alloc.vec.Vec T) (v4 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => check.prove.inner_loop.body BigInst v v1 v2 v3 v4
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::inner]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.inner
  {T : Type} (BigInst : check.Big T) (r : check.prove.Rows T) :
  Result store.Data
  := do
  let i := alloc.vec.Vec.len r.inputs
  let out := alloc.vec.Vec.with_capacity T i
  let i1 := alloc.vec.Vec.len r.inputs
  let out1 ←
    check.prove.inner_loop BigInst { start := 0#usize, «end» := i1 } 
      r.lin r.ends r.left r.right r.inputs out
  BigInst.WholeInst.wrap out1

/-- [seed_engine::check::prove::enter]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.enter_loop.body
  {T : Type} (BigInst : check.Big T)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize)) (inputs : store.Data)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec T)
  (v2 : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    (alloc.vec.Vec T)) ((alloc.vec.Vec T) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some k1 =>
    let (row, product) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) v k1
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v1 row
    let s ← BigInst.WholeInst.of inputs
    let t1 ← Slice.index_usize s k1
    let t2 ← BigInst.WholeInst.minus t t1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v1 row
    let s1 ← BigInst.WholeInst.of inputs
    let t3 ← Slice.index_usize s1 k1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v2
        product
    let v3 := index_mut_back1 t3
    let v4 := index_mut_back t2
    ok (cont (iter1, v4, v3))

/-- [seed_engine::check::prove::enter]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.enter_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec T) (v1 : alloc.vec.Vec T)
  (v2 : alloc.vec.Vec (Std.Usize × Std.Usize)) (inputs : store.Data) :
  Result ((alloc.vec.Vec T) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, v3, v4) => check.prove.enter_loop.body BigInst v2 inputs iter1
      v3 v4)
    (iter, v, v1)

/-- [seed_engine::check::prove::enter]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.enter
  {T : Type} (BigInst : check.Big T) (r : check.prove.Rows T)
  (inputs : store.Data) :
  Result (check.prove.Rows T)
  := do
  let i := alloc.vec.Vec.len r.inputs
  let (v, v1) ←
    check.prove.enter_loop BigInst { start := 0#usize, «end» := i } r.lin
      r.right r.inputs inputs
  ok { r with lin := v, right := v1 }

/-- [seed_engine::check::prove::values]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.values_loop.body
  {T : Type} (BigInst : check.Big T) (v : alloc.vec.Vec T)
  (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec T) (v3 : alloc.vec.Vec T)
  (v4 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ←
      check.prove.value BigInst
        { lin := v, ends := v1, left := v2, right := v3, inputs := v4 } i
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::values]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.values_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec T) (v1 : alloc.vec.Vec Std.Usize) (v2 : alloc.vec.Vec T)
  (v3 : alloc.vec.Vec T) (v4 : alloc.vec.Vec (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => check.prove.values_loop.body BigInst v v1 v2 v3 v4
      iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::values]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.values
  {T : Type} (BigInst : check.Big T) (r : check.prove.Rows T) :
  Result store.Data
  := do
  let i := alloc.vec.Vec.len r.lin
  let out := alloc.vec.Vec.with_capacity T i
  let i1 := alloc.vec.Vec.len r.lin
  let out1 ←
    check.prove.values_loop BigInst { start := 0#usize, «end» := i1 } 
      r.lin r.ends r.left r.right r.inputs out
  BigInst.WholeInst.wrap out1

/-- [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Grid}::drop]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.Insts.CoreOpsDropDrop.drop
  (self : check.prove.Grid) : Result check.prove.Grid := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.left
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.right
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.lin
  ok { self with left := v, right := v1, lin := v2 }

/-- Trait implementation: [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Grid}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Grid.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  check.prove.Grid := {
  drop := check.prove.Grid.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::check::prove::add_lanes]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.add_lanes_loop.body
  (x : Slice Std.U32) (y : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some o1 =>
    let i ← Slice.index_usize x o1
    let i1 ← Slice.index_usize y o1
    let i2 ← lift (core.num.U32.wrapping_mul i i1)
    let i3 ← Slice.index_usize «to» o1
    let i4 ← lift (core.num.U32.wrapping_add i2 i3)
    let i5 ← fp.reduce i4
    let s ← Slice.update «to» o1 i5
    ok (cont (iter1, s))

/-- [seed_engine::check::prove::add_lanes]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.add_lanes_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32)
  (x : Slice Std.U32) (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => check.prove.add_lanes_loop.body x y iter1 to1)
    (iter, «to»)

/-- [seed_engine::check::prove::add_lanes]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.add_lanes
  («to» : Slice Std.U32) (x : Slice Std.U32) (y : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len «to»
  check.prove.add_lanes_loop { start := 0#usize, «end» := i } «to» x y

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::values]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Grid.values_loop0_loop0.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32) (outer : Std.Usize)
  (cols : Std.Usize) (inner : Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let i1 ← i / cols
    let i2 ← i1 * inner
    let i3 ← i2 + b
    let i4 ← i3 * outer
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i4 }
    let i5 ← i % cols
    let i6 ← i5 * inner
    let i7 ← i6 + b
    let i8 ← i7 * outer
    let y ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v1 { start := i8 }
    let i9 ← i * outer
    let i10 ← i + 1#usize
    let i11 ← i10 * outer
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) out { start := i9, «end» := i11 }
    let s1 ← check.prove.add_lanes s x y
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::values]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Grid.values_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (outer : Std.Usize) (cols : Std.Usize)
  (inner : Std.Usize) (out : alloc.vec.Vec Std.U32) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => check.prove.Grid.values_loop0_loop0.body v v1 outer
      cols inner i iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::values]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Grid.values_loop0.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32) (outer : Std.Usize)
  (cols : Std.Usize) (inner : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ←
      check.prove.Grid.values_loop0_loop0 { start := 0#usize, «end» := inner }
        v v1 outer cols inner out i
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::values]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Grid.values_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (outer : Std.Usize) (cols : Std.Usize)
  (inner : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => check.prove.Grid.values_loop0.body v v1 outer cols
      inner iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::values]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.values
  (self : check.prove.Grid) : Result (alloc.vec.Vec Std.U32) := do
  let outer ← Array.index_usize self.sizes 0#usize
  let rows ← Array.index_usize self.sizes 1#usize
  let cols ← Array.index_usize self.sizes 2#usize
  let inner ← Array.index_usize self.sizes 3#usize
  let out ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.lin
  let i ← rows * cols
  check.prove.Grid.values_loop0 { start := 0#usize, «end» := i } self.left
    self.right outer cols inner out

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weighed]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Grid.weighed_loop.body
  (v : alloc.vec.Vec Std.U32) (w : Slice fp.P) (b : Std.Usize) (o : Std.Usize)
  (outer : Std.Usize) (inner : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (x : fp.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Sum) fp.Sum)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done x)
  | some r =>
    let i ← r * inner
    let i1 ← i + b
    let i2 ← i1 * outer
    let i3 ← i2 + o
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i3
    let i5 ← r * outer
    let i6 ← i5 + o
    let p ← Slice.index_usize w i6
    let x1 ← fp.Sum.add_shifted x i4 0#usize p
    let i7 ← r + 1#usize
    let i8 ← i7 % fp.TERMS
    if i8 = 0#usize
    then
      let held ← fp.Sum.reduce x1
      let x2 ← fp.Sum.Insts.CoreDefaultDefault.default
      let x3 ← fp.Sum.add_shifted x2 1#u32 0#usize held
      ok (cont (iter1, x3))
    else ok (cont (iter1, x1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weighed]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Grid.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (w : Slice fp.P) (b : Std.Usize) (o : Std.Usize) (outer : Std.Usize)
  (inner : Std.Usize) (x : fp.Sum) :
  Result fp.Sum
  := do
  loop
    (fun (iter1, x1) => check.prove.Grid.weighed_loop.body v w b o outer inner
      iter1 x1)
    (iter, x)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weighed]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.weighed
  (self : check.prove.Grid) (w : Slice fp.P) (b : Std.Usize) (o : Std.Usize) :
  Result fp.P
  := do
  let x ← fp.Sum.Insts.CoreDefaultDefault.default
  let outer ← Array.index_usize self.sizes 0#usize
  let rows ← Array.index_usize self.sizes 1#usize
  let inner ← Array.index_usize self.sizes 3#usize
  let x1 ←
    check.prove.Grid.weighed_loop { start := 0#usize, «end» := rows } 
      self.left w b o outer inner x
  let out ← fp.Sum.reduce x1
  let _ ←
    zeroize.Zeroize.Blanket.zeroize fp.Sum.Insts.ZeroizeDefaultIsZeroes x1
  ok out

/-- [seed_engine::check::prove::along]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.along_loop.body
  (v : Slice Std.U32) («at» : Std.Usize) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 26#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    26#usize)) (Array Std.U32 26#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * step
    let i1 ← «at» + i
    let i2 ← Slice.index_usize v i1
    let a ← Array.update out c i2
    ok (cont (iter1, a))

/-- [seed_engine::check::prove::along]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.along_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  («at» : Std.Usize) (step : Std.Usize) (out : Array Std.U32 26#usize) :
  Result (Array Std.U32 26#usize)
  := do
  loop
    (fun (iter1, out1) => check.prove.along_loop.body v «at» step iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::along]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.along
  (v : Slice Std.U32) («at» : Std.Usize) (step : Std.Usize) (count : Std.Usize)
  :
  Result fp.P
  := do
  let out := Array.repeat 26#usize 0#u32
  let out1 ←
    check.prove.along_loop { start := 0#usize, «end» := count } v «at» step out
  ok out1

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weigh]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Grid.weigh_loop0_loop0.body
  (a : Array Std.Usize 4#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (o : Option Std.Usize) (o1 : Option Std.Usize) (outer : Std.Usize)
  (cols : Std.Usize) (inner : Std.Usize) (w : alloc.vec.Vec fp.P)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pile : check.prove.Pile fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Pile
    fp.P)) (check.prove.Pile fp.P))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done pile)
  | some o3 =>
    let s := alloc.vec.Vec.deref v1
    let i ← b * outer
    let i1 ← i + o3
    let i2 ← inner * outer
    let y ← check.prove.along s i1 i2 cols
    let s1 := alloc.vec.Vec.deref w
    let p ←
      check.prove.Grid.weighed
        { sizes := a, left := v, right := v1, lin := v2, ends := o, reads := o1
        } s1 b o3
    let v3 ← alloc.vec.Vec.push pile.x p
    let v4 ← alloc.vec.Vec.push pile.y y
    let _ ← zeroize.Zeroize.Blanket.zeroize fp.P.Insts.ZeroizeDefaultIsZeroes y
    ok (cont (iter1, { pile with x := v3, y := v4 }))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weigh]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Grid.weigh_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 4#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (o : Option Std.Usize) (o1 : Option Std.Usize)
  (pile : check.prove.Pile fp.P) (outer : Std.Usize) (cols : Std.Usize)
  (inner : Std.Usize) (w : alloc.vec.Vec fp.P) (b : Std.Usize) :
  Result (check.prove.Pile fp.P)
  := do
  loop
    (fun (iter1, pile1) => check.prove.Grid.weigh_loop0_loop0.body a v v1 v2 o
      o1 outer cols inner w b iter1 pile1)
    (iter, pile)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weigh]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Grid.weigh_loop0.body
  (a : Array Std.Usize 4#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec Std.U32)
  (o : Option Std.Usize) (o1 : Option Std.Usize) (outer : Std.Usize)
  (cols : Std.Usize) (inner : Std.Usize) (w : alloc.vec.Vec fp.P)
  (iter : core.ops.range.Range Std.Usize) (pile : check.prove.Pile fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Pile
    fp.P)) (check.prove.Pile fp.P))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done pile)
  | some b =>
    let pile1 ←
      check.prove.Grid.weigh_loop0_loop0 { start := 0#usize, «end» := outer } a
        v v1 v2 o o1 pile outer cols inner w b
    ok (cont (iter1, pile1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weigh]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Grid.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.Usize 4#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (v2 : alloc.vec.Vec Std.U32) (o : Option Std.Usize) (o1 : Option Std.Usize)
  (pile : check.prove.Pile fp.P) (outer : Std.Usize) (cols : Std.Usize)
  (inner : Std.Usize) (w : alloc.vec.Vec fp.P) :
  Result (check.prove.Pile fp.P)
  := do
  loop
    (fun (iter1, pile1) => check.prove.Grid.weigh_loop0.body a v v1 v2 o o1
      outer cols inner w iter1 pile1)
    (iter, pile)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weigh]: loop body 2:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Grid.weigh_loop1.body
  (v : alloc.vec.Vec Std.U32) (outer : Std.Usize) (cols : Std.Usize)
  (w : alloc.vec.Vec fp.P) (iter : core.ops.range.Range Std.Usize)
  (pile : check.prove.Pile fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Pile
    fp.P)) (check.prove.Pile fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pile)
  | some i =>
    let s := alloc.vec.Vec.deref v
    let i1 ← i / outer
    let i2 ← i1 * cols
    let i3 ← i2 * outer
    let i4 ← i % outer
    let i5 ← i3 + i4
    let row ← check.prove.along s i5 outer cols
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) w i
    let p1 ← fp.P.times p row
    let p2 ← fp.P.minus pile.z p1
    let _ ←
      zeroize.Zeroize.Blanket.zeroize fp.P.Insts.ZeroizeDefaultIsZeroes row
    ok (cont (iter1, { pile with z := p2 }))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weigh]: loop 2:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Grid.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (pile : check.prove.Pile fp.P) (outer : Std.Usize) (cols : Std.Usize)
  (w : alloc.vec.Vec fp.P) :
  Result (check.prove.Pile fp.P)
  := do
  loop
    (fun (iter1, pile1) => check.prove.Grid.weigh_loop1.body v outer cols w
      iter1 pile1)
    (iter, pile)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::weigh]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.weigh
  (self : check.prove.Grid) (coins : mldsa.keccak.Stream)
  (pile : check.prove.Pile fp.P) :
  Result (mldsa.keccak.Stream × (check.prove.Pile fp.P))
  := do
  let outer ← Array.index_usize self.sizes 0#usize
  let rows ← Array.index_usize self.sizes 1#usize
  let cols ← Array.index_usize self.sizes 2#usize
  let inner ← Array.index_usize self.sizes 3#usize
  let i ← rows * outer
  let (coins1, w) ←
    fp.P.Insts.Seed_engineCheckWhole.draw_many coins i (alloc.vec.Vec.new fp.P)
  let pile1 ←
    check.prove.Grid.weigh_loop0 { start := 0#usize, «end» := inner }
      self.sizes self.left self.right self.lin self.ends self.reads pile outer
      cols inner w
  let i1 ← rows * outer
  let pile2 ←
    check.prove.Grid.weigh_loop1 { start := 0#usize, «end» := i1 } self.lin
      pile1 outer cols w
  ok (coins1, pile2)

/-- [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Star}::drop]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))) (alloc.vec.Vec
    (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let ((i1, i2, v1), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.Usize
        × Std.Usize × (alloc.vec.Vec Std.U64))) v i
    let v2 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) v1
    let v3 := index_mut_back (i1, i2, v2)
    ok (cont (iter1, v3))

/-- [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Star}::drop]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64))) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, v1) => check.prove.Star.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 v1)
    (iter, v)

/-- [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Star}::drop]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.Insts.CoreOpsDropDrop.drop
  (self : check.prove.Star) : Result check.prove.Star := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.lin
  let i := alloc.vec.Vec.len self.lefts
  let v1 ←
    check.prove.Star.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := i } self.lefts
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.rights
  ok { self with lin := v, lefts := v1, rights := v2 }

/-- [seed_engine::check::prove::lay]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.lay_loop0_loop0.body
  (x : Slice Std.U64) (count : Std.Usize) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (value : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some c =>
    let i ← c * count
    let i1 ← i + l
    let i2 ← Slice.index_usize x i1
    let a ← Array.update value c i2
    ok (cont (iter1, a))

/-- [seed_engine::check::prove::lay]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.lay_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (count : Std.Usize) (l : Std.Usize) (value : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, value1) => check.prove.lay_loop0_loop0.body x count l iter1
      value1)
    (iter, value)

/-- [seed_engine::check::prove::lay]: loop body 2:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.lay_loop0_loop1.body
  («at» : Std.Usize) (len : Std.Usize) (l : Std.Usize)
  (value : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (points : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some c =>
    let i ← c * len
    let i1 ← «at» + l
    let i2 ← i1 % len
    let i3 ← i + i2
    let («to», index_mut_back) ← Slice.index_mut_usize points i3
    let i4 ← Array.index_usize value c
    let to1 ← lift (core.num.U64.wrapping_add «to» i4)
    let s := index_mut_back to1
    ok (cont (iter1, s))

/-- [seed_engine::check::prove::lay]: loop 2:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.lay_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U64)
  («at» : Std.Usize) (len : Std.Usize) (l : Std.Usize)
  (value : Array Std.U64 8#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, points1) => check.prove.lay_loop0_loop1.body «at» len l value
      iter1 points1)
    (iter, points)

/-- [seed_engine::check::prove::lay]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.lay_loop0.body
  (i : Std.Usize) (i1 : Std.U8) (x : Slice Std.U64) («at» : Std.Usize)
  (len : Std.Usize) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (points : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some l =>
    let value := Array.repeat 8#usize 0#u64
    let value1 ←
      check.prove.lay_loop0_loop0 { start := 0#usize, «end» := i } x count l
        value
    let i2 ← «at» + l
    let i3 ← i2 / len
    let a ← Array.index_usize «by» i3
    let value2 ← gr.mul { m := i, low := i1 } value1 a
    let points1 ←
      check.prove.lay_loop0_loop1 { start := 0#usize, «end» := i } points «at»
        len l value2
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) value2
    ok (cont (iter1, points1))

/-- [seed_engine::check::prove::lay]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.lay_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (points : Slice Std.U64) (x : Slice Std.U64) («at» : Std.Usize)
  (len : Std.Usize) (count : Std.Usize)
  («by» : Array (Array Std.U64 8#usize) 8#usize) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, points1) => check.prove.lay_loop0.body i i1 x «at» len count
      «by» iter1 points1)
    (iter, points)

/-- [seed_engine::check::prove::lay]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.lay
  (e : small.Small) (points : Slice Std.U64) (x : Slice Std.U64)
  («at» : Std.Usize) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len points
  let len ← i / e.m
  let i1 := Slice.len x
  let count ← i1 / e.m
  let «by» ← gr.columns e gr.ONE
  check.prove.lay_loop0 { start := 0#usize, «end» := count } e.m e.low points x
    «at» len count «by»

/-- Trait implementation: [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Star}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Star.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  check.prove.Star := {
  drop := check.prove.Star.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::check::prove::add_words]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.add_words_loop.body
  (b : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (core.num.U64.wrapping_add i1 i2)
    let s ← Slice.update a i i3
    ok (cont (iter1, s))

/-- [seed_engine::check::prove::add_words]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.add_words_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => check.prove.add_words_loop.body b iter1 a1)
    (iter, a)

/-- [seed_engine::check::prove::add_words]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.add_words
  (a : Slice Std.U64) (b : Slice Std.U64) : Result (Slice Std.U64) := do
  let i := Slice.len a
  check.prove.add_words_loop { start := 0#usize, «end» := i } a b

/-- [seed_engine::check::prove::weighted]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.weighted_loop.body
  («by» : Slice (Array Std.U32 256#usize)) (planes : Slice Std.U64)
  (lane : Std.Usize) (minus : Bool) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some c =>
    let i ← c * count
    let i1 ← i + lane
    let i2 ← Slice.index_usize planes i1
    let x ← lift (UScalar.cast .U32 i2)
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut «to»)
    let a ← Slice.index_usize «by» c
    let x1 ← if minus
             then core.num.U32.wrapping_neg x
             else ok x
    let s1 ← lam.add_scaled U32.Insts.Seed_engineLamWord s a x1
    let to1 := to_slice_mut_back s1
    ok (cont (iter1, to1))

/-- [seed_engine::check::prove::weighted]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.weighted_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Array Std.U32 256#usize)
  («by» : Slice (Array Std.U32 256#usize)) (planes : Slice Std.U64)
  (lane : Std.Usize) (minus : Bool) (count : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, to1) => check.prove.weighted_loop.body «by» planes lane minus
      count iter1 to1)
    (iter, «to»)

/-- [seed_engine::check::prove::weighted]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.weighted
  («to» : Array Std.U32 256#usize) («by» : Slice (Array Std.U32 256#usize))
  (planes : Slice Std.U64) (lane : Std.Usize) (minus : Bool) :
  Result (Array Std.U32 256#usize)
  := do
  let i := Slice.len planes
  let i1 := Slice.len «by»
  let count ← i / i1
  let i2 := Slice.len «by»
  check.prove.weighted_loop { start := 0#usize, «end» := i2 } «to» «by» planes
    lane minus count

/-- [seed_engine::check::prove::narrow]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.narrow_loop.body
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

/-- [seed_engine::check::prove::narrow]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice lam.Lam)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => check.prove.narrow_loop.body v iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::narrow]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.narrow
  (v : Slice lam.Lam) : Result (alloc.vec.Vec (Array Std.U32 256#usize)) := do
  let i := Slice.len v
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i
  let i1 := Slice.len v
  check.prove.narrow_loop { start := 0#usize, «end» := i1 } v out

/-- [seed_engine::check::prove::times_all]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.times_all_loop.body
  (z : Slice lam.Lam) (w : lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let l ← Slice.index_usize z c
    let l1 ← lam.Lam.times l w check.prove.BITS
    let out1 ← alloc.vec.Vec.push out l1
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::times_all]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.times_all_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice lam.Lam) (w : lam.Lam)
  (out : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, out1) => check.prove.times_all_loop.body z w iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::times_all]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.times_all
  (z : Slice lam.Lam) (w : lam.Lam) : Result (alloc.vec.Vec lam.Lam) := do
  let i := Slice.len z
  let out := alloc.vec.Vec.with_capacity lam.Lam i
  let i1 := Slice.len z
  check.prove.times_all_loop { start := 0#usize, «end» := i1 } z w out

/-- [seed_engine::check::prove::powers_of]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.powers_of_loop.body
  (zeta : lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (powers : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        powers i
    let l1 ← lam.Lam.times l zeta check.prove.BITS
    let i1 ← i + 1#usize
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        powers i1
    let powers1 := index_mut_back l1
    ok (cont (iter1, powers1))

/-- [seed_engine::check::prove::powers_of]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.powers_of_loop
  (iter : core.ops.range.Range Std.Usize) (zeta : lam.Lam)
  (powers : alloc.vec.Vec lam.Lam) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, powers1) => check.prove.powers_of_loop.body zeta iter1
      powers1)
    (iter, powers)

/-- [seed_engine::check::prove::powers_of]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.powers_of
  (zeta : lam.Lam) : Result (alloc.vec.Vec lam.Lam) := do
  let l ← lam.Lam.Insts.Seed_engineCheckWhole.node 1#usize
  let powers ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone l 257#usize
  check.prove.powers_of_loop { start := 0#usize, «end» := 256#usize } zeta
    powers

/-- [seed_engine::check::prove::{seed_engine::check::prove::Weights}::step]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Weights.step_loop.body
  (self : check.prove.Weights) (count : Std.Usize) («at» : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ends : Array lam.Lam 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array lam.Lam
    2#usize)) (Array lam.Lam 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ends)
  | some n =>
    let i1 ← 255#usize * n
    let i2 ← i + i1
    let i3 ← i2 % 256#usize
    let lane ← «at» + i3
    let i4 ← lane % count
    let i5 ← i4 / 256#usize
    let i6 ← 1#usize + i5
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        self.w i6
    let i7 ← lane % count
    let i8 ← i7 % 256#usize
    let i9 ← i8 + n
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        self.powers i9
    let weight ← lam.Lam.times l l1 check.prove.BITS
    let i10 ← lane / count
    let l2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        self.z i10
    let l3 ← lam.Lam.times weight l2 check.prove.BITS
    let a ← Array.update ends n l3
    ok (cont (iter1, a))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Weights}::step]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Weights.step_loop
  (iter : core.ops.range.Range Std.Usize) (self : check.prove.Weights)
  (count : Std.Usize) («at» : Std.Usize) (i : Std.Usize)
  (ends : Array lam.Lam 2#usize) :
  Result (Array lam.Lam 2#usize)
  := do
  loop
    (fun (iter1, ends1) => check.prove.Weights.step_loop.body self count «at» i
      iter1 ends1)
    (iter, ends)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Weights}::step]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Weights.step
  (self : check.prove.Weights) (count : Std.Usize) («at» : Std.Usize)
  (i : Std.Usize) :
  Result lam.Lam
  := do
  let ends := Array.repeat 2#usize lam.Lam.ZERO
  let ends1 ←
    check.prove.Weights.step_loop { start := 0#usize, «end» := 2#usize } self
      count «at» i ends
  if i = 0#usize
  then
    let l ← Array.index_usize ends1 0#usize
    let l1 ← Array.index_usize ends1 1#usize
    lam.Lam.plus l l1 check.prove.BITS
  else
    let l ← Array.index_usize ends1 0#usize
    let l1 ← Array.index_usize ends1 1#usize
    lam.Lam.minus l l1 check.prove.BITS

/-- [seed_engine::check::prove::add_turned]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.add_turned_loop.body
  («by» : Slice (Array Std.U32 256#usize)) (left : Slice Std.U64)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i1 ← b % 256#usize
    let i2 ← b - i1
    let i3 ← b + i
    let i4 ← i3 % 256#usize
    let «from» ← i2 + i4
    let (a, index_mut_back) ← Slice.index_mut_usize sum b
    let i5 ← b % 256#usize
    let i6 ← i5 + i
    let a1 ← check.prove.weighted a «by» left «from» (i6 > 255#usize)
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [seed_engine::check::prove::add_turned]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.add_turned_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize))
  («by» : Slice (Array Std.U32 256#usize)) (left : Slice Std.U64)
  (i : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => check.prove.add_turned_loop.body «by» left i iter1
      sum1)
    (iter, sum)

/-- [seed_engine::check::prove::add_turned]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.add_turned
  (sum : Slice (Array Std.U32 256#usize))
  («by» : Slice (Array Std.U32 256#usize)) (left : Slice Std.U64)
  (i : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i1 := Slice.len sum
  check.prove.add_turned_loop { start := 0#usize, «end» := i1 } sum «by» left i

/-- [seed_engine::check::prove::unwind]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.unwind_loop.body
  (v : alloc.vec.Vec lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (x : Slice lam.Lam) (next : lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam) ×
    lam.Lam) ((Slice lam.Lam) × lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, next))
  | some k1 =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) v
        0#usize
    let l1 ← lam.Lam.times next l check.prove.BITS
    let i ← 255#usize - k1
    let l2 ← Slice.index_usize x i
    let next1 ← lam.Lam.plus l1 l2 check.prove.BITS
    let i1 ← 255#usize - k1
    let s ← Slice.update x i1 next1
    ok (cont (iter1, s, next1))

/-- [seed_engine::check::prove::unwind]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.unwind_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice lam.Lam)
  (v : alloc.vec.Vec lam.Lam) (next : lam.Lam) :
  Result ((Slice lam.Lam) × lam.Lam)
  := do
  loop
    (fun (iter1, x1, next1) => check.prove.unwind_loop.body v iter1 x1 next1)
    (iter, x, next)

/-- [seed_engine::check::prove::unwind]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.unwind
  (x : Slice lam.Lam) («by» : check.prove.Weights) («over» : lam.Lam) :
  Result (Slice lam.Lam)
  := do
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice lam.Lam)
      «by».powers { «end» := 256#usize }
  let l ← lam.Lam.Insts.Seed_engineCheckWhole.dot s x
  let l1 ← lam.Lam.times l «over» check.prove.BITS
  let next ← lam.Lam.minus lam.Lam.ZERO l1 check.prove.BITS
  let (x1, next1) ←
    check.prove.unwind_loop { start := 0#usize, «end» := 256#usize } x 
      «by».w next
  let _ ←
    zeroize.Zeroize.Blanket.zeroize lam.Lam.Insts.ZeroizeDefaultIsZeroes next1
  ok x1

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::products]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.products_loop.body
  (s : small.Small) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let i1 := alloc.vec.Vec.len v1
    let i2 ← i1 / s.m
    let out1 ← out + i2
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::products]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.products_loop
  (iter : core.ops.range.Range Std.Usize) (s : small.Small)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => check.prove.Star.products_loop.body s v iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::products]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.products
  (self : check.prove.Star) : Result Std.Usize := do
  let i := alloc.vec.Vec.len self.rights
  check.prove.Star.products_loop { start := 0#usize, «end» := i } self.e
    self.rights 0#usize

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::like]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.like_loop0.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × (alloc.vec.Vec Std.U64))) v i
    let y ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × (alloc.vec.Vec Std.U64))) v1 i
    let (i1, i2, v2) := x
    let (i3, i4, v3) := y
    let i5 := alloc.vec.Vec.len v2
    let i6 := alloc.vec.Vec.len v3
    ok (cont (iter1, good && (((i1 = i3) && (i2 = i4)) && (i5 = i6))))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::like]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.like_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => check.prove.Star.like_loop0.body v v1 iter1 good1)
    (iter, good)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::like]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.like_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let i1 := alloc.vec.Vec.len v2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v1 i
    let i2 := alloc.vec.Vec.len v3
    ok (cont (iter1, good && (i1 = i2)))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::like]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.like_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => check.prove.Star.like_loop1.body v v1 iter1 good1)
    (iter, good)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::like]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.like
  (self : check.prove.Star) (b : check.prove.Star) : Result Bool := do
  let i := alloc.vec.Vec.len self.lin
  let i1 := alloc.vec.Vec.len b.lin
  let i2 := alloc.vec.Vec.len self.lefts
  let i3 := alloc.vec.Vec.len b.lefts
  let i4 := alloc.vec.Vec.len self.rights
  let i5 := alloc.vec.Vec.len b.rights
  let (good, i6) ←
    if ((i = i1) && (i2 = i3)) && (i4 = i5)
    then let i7 := alloc.vec.Vec.len self.lefts
         ok (true, i7)
    else ok (false, 0#usize)
  let good1 ←
    check.prove.Star.like_loop0 { start := 0#usize, «end» := i6 } self.lefts
      b.lefts good
  let i7 ← if good1
           then ok (alloc.vec.Vec.len self.rights)
           else ok 0#usize
  check.prove.Star.like_loop1 { start := 0#usize, «end» := i7 } self.rights
    b.rights good1

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::add]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.add_loop0.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))) (alloc.vec.Vec
    (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some k1 =>
    let ((i, i1, v2), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.Usize
        × Std.Usize × (alloc.vec.Vec Std.U64))) v1 k1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let (_, _, v3) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × (alloc.vec.Vec Std.U64))) v k1
    let s1 := alloc.vec.Vec.deref v3
    let s2 ← check.prove.add_words s s1
    let v4 := deref_mut_back s2
    let v5 := index_mut_back (i, i1, v4)
    ok (cont (iter1, v5))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::add]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.add_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64))) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, v2) => check.prove.Star.add_loop0.body v1 iter1 v2)
    (iter, v)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::add]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.add_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some k1 =>
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v1 k1
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v k1
    let s1 := alloc.vec.Vec.deref v3
    let s2 ← check.prove.add_words s s1
    let v4 := deref_mut_back s2
    let v5 := index_mut_back v4
    ok (cont (iter1, v5))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::add]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.add_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, v2) => check.prove.Star.add_loop1.body v1 iter1 v2)
    (iter, v)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::add]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.add
  (self : check.prove.Star) (b : check.prove.Star) :
  Result check.prove.Star
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.lin)
  let s1 := alloc.vec.Vec.deref b.lin
  let s2 ← check.prove.add_words s s1
  let i := alloc.vec.Vec.len self.lefts
  let v := deref_mut_back s2
  let v1 ←
    check.prove.Star.add_loop0 { start := 0#usize, «end» := i } self.lefts
      b.lefts
  let i1 := alloc.vec.Vec.len self.rights
  let v2 ←
    check.prove.Star.add_loop1 { start := 0#usize, «end» := i1 } self.rights
      b.rights
  ok { self with lin := v, lefts := v1, rights := v2 }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::constants]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.constants_loop0.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k1 =>
    let (_, _, v1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × (alloc.vec.Vec Std.U64))) v k1
    let s := alloc.vec.Vec.deref v1
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 all s
    ok (cont (iter1, all1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::constants]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.constants_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => check.prove.Star.constants_loop0.body v iter1 all1)
    (iter, all)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::constants]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.constants_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k1 =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v k1
    let s := alloc.vec.Vec.deref v1
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 all s
    ok (cont (iter1, all1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::constants]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.constants_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (all : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, all1) => check.prove.Star.constants_loop1.body v iter1 all1)
    (iter, all)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::constants]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.constants
  (self : check.prove.Star) : Result (alloc.vec.Vec Std.U64) := do
  let all ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.lin
  let i := alloc.vec.Vec.len self.lefts
  let all1 ←
    check.prove.Star.constants_loop0 { start := 0#usize, «end» := i }
      self.lefts all
  let i1 := alloc.vec.Vec.len self.rights
  check.prove.Star.constants_loop1 { start := 0#usize, «end» := i1 }
    self.rights all1

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::any]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.any_loop0.body
  (s : small.Small)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let («at», right, left) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × (alloc.vec.Vec Std.U64))) v i
    let s1 := alloc.vec.Vec.deref left
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v1 right
    let s2 := alloc.vec.Vec.deref v2
    let star ← lam.star s s1 s2 17#usize
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rows)
    let s4 := alloc.vec.Vec.deref star
    let s5 ← check.prove.lay s s3 s4 «at»
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes) star
    let rows1 := deref_mut_back s5
    ok (cont (iter1, rows1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::any]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.any_loop0
  (iter : core.ops.range.Range Std.Usize) (s : small.Small)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (rows : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, rows1) => check.prove.Star.any_loop0.body s v v1 iter1 rows1)
    (iter, rows)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::any]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.any_loop1.body
  (rows : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) rows
        i
    let i2 ← gr.mask 17#usize
    let i3 ← lift (i1 &&& i2)
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::any]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.any_loop1
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.U64)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => check.prove.Star.any_loop1.body rows iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::any]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.any (self : check.prove.Star) : Result Std.U64 := do
  let rows ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.lin
  let i := alloc.vec.Vec.len self.lefts
  let rows1 ←
    check.prove.Star.any_loop0 { start := 0#usize, «end» := i } self.e
      self.lefts self.rights rows
  let i1 := alloc.vec.Vec.len rows1
  let out ←
    check.prove.Star.any_loop1 { start := 0#usize, «end» := i1 } rows1 0#u64
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) rows1
  ok out

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::group]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.group_loop0_loop0.body
  (v : alloc.vec.Vec Std.U64) (powers : Slice lam.Lam) (count : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some c =>
    let (l, index_mut_back) ← Slice.index_mut_usize sums c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut l)
    let i1 ← i % 256#usize
    let l1 ← Slice.index_usize powers i1
    let i2 ← c * count
    let i3 ← i2 + i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i3
    let s1 ← lam.add_scaled U64.Insts.Seed_engineLamWord s l1 i4
    let a := to_slice_mut_back s1
    let s2 := index_mut_back a
    ok (cont (iter1, s2))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::group]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.group_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (powers : Slice lam.Lam) (sums : Slice lam.Lam) (count : Std.Usize)
  (i : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, sums1) => check.prove.Star.group_loop0_loop0.body v powers
      count i iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::group]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.group_loop0.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U64) (powers : Slice lam.Lam)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice lam.Lam))
    (Slice lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i1 =>
    let sums1 ←
      check.prove.Star.group_loop0_loop0 { start := 0#usize, «end» := i } v
        powers sums count i1
    ok (cont (iter1, sums1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::group]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.group_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (powers : Slice lam.Lam) (sums : Slice lam.Lam)
  (count : Std.Usize) :
  Result (Slice lam.Lam)
  := do
  loop
    (fun (iter1, sums1) => check.prove.Star.group_loop0.body i v powers count
      iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::group]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.group
  (self : check.prove.Star) (powers : Slice lam.Lam) («from» : Std.Usize)
  («to» : Std.Usize) (sums : Slice lam.Lam) :
  Result (Slice lam.Lam)
  := do
  let i := alloc.vec.Vec.len self.lin
  let count ← i / self.e.m
  let sums1 ←
    core.slice.Slice.fill lam.Lam.Insts.CoreCloneClone sums lam.Lam.ZERO
  check.prove.Star.group_loop0 { start := «from», «end» := «to» } self.e.m
    self.lin powers sums1 count

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::linear]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.linear_loop.body
  (i : Std.Usize) (i1 : Std.U8) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) («by» : check.prove.Weights)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (z : lam.Lam)
  (sums : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × lam.Lam ×
    (alloc.vec.Vec lam.Lam)) (lam.Lam × (alloc.vec.Vec lam.Lam)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, sums))
  | some g =>
    let i2 ← g + 1#usize
    let i3 ← 256#usize * i2
    let «to» ←
      if count < i3
      then ok count
      else do
           let i4 ← g + 1#usize
           256#usize * i4
    let s := alloc.vec.Vec.deref «by».powers
    let i4 ← 256#usize * g
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s2 ←
      check.prove.Star.group
        { e := { m := i, low := i1 }, lin := v, lefts := v1, rights := v2 } s
        i4 «to» s1
    let s3 := alloc.vec.Vec.deref «by».z
    let i5 ← 1#usize + g
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        «by».w i5
    let v3 ← check.prove.times_all s3 l
    let s4 := alloc.vec.Vec.deref v3
    let sums1 := deref_mut_back s2
    let s5 := alloc.vec.Vec.deref sums1
    let l1 ← lam.Lam.Insts.Seed_engineCheckWhole.dot s4 s5
    let z1 ← lam.Lam.minus z l1 check.prove.BITS
    ok (cont (iter1, z1, sums1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::linear]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.linear_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) («by» : check.prove.Weights)
  (z : lam.Lam) (count : Std.Usize) (sums : alloc.vec.Vec lam.Lam) :
  Result (lam.Lam × (alloc.vec.Vec lam.Lam))
  := do
  loop
    (fun (iter1, z1, sums1) => check.prove.Star.linear_loop.body i i1 v v1 v2
      «by» count iter1 z1 sums1)
    (iter, z, sums)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::linear]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.linear
  (self : check.prove.Star) («by» : check.prove.Weights) (z : lam.Lam) :
  Result lam.Lam
  := do
  let i := alloc.vec.Vec.len self.lin
  let count ← i / self.e.m
  let sums ←
    alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone lam.Lam.ZERO self.e.m
  let i1 ← core.num.Usize.div_ceil count 256#usize
  let (z1, sums1) ←
    check.prove.Star.linear_loop { start := 0#usize, «end» := i1 } self.e.m
      self.e.low self.lin self.lefts self.rights «by» z count sums
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      lam.Lam.Insts.ZeroizeDefaultIsZeroes) sums1
  ok z1

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::steps]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.steps_loop.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  («by» : check.prove.Weights) (r : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U32
    256#usize))) (Slice (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k1 =>
    let i ← k1 / 256#usize
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × (alloc.vec.Vec Std.U64))) v i
    let i1 ← k1 % 256#usize
    let («at», right, left) := t
    let i2 ← «at» + i1
    let i3 ← i2 % count
    let b ← core.num.Usize.is_multiple_of i3 256#usize
    if (right = r) && ((i1 = 0#usize) || b)
    then
      let s := alloc.vec.Vec.deref «by».z
      let l ← check.prove.Weights.step «by» count «at» i1
      let v1 ← check.prove.times_all s l
      let s1 := alloc.vec.Vec.deref v1
      let v2 ← check.prove.narrow s1
      let s2 := alloc.vec.Vec.deref v2
      let s3 := alloc.vec.Vec.deref left
      let sum1 ← check.prove.add_turned sum s2 s3 i1
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::steps]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.steps_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  («by» : check.prove.Weights) (r : Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) (count : Std.Usize) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => check.prove.Star.steps_loop.body v «by» r count iter1
      sum1)
    (iter, sum)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::steps]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.steps
  (self : check.prove.Star) («by» : check.prove.Weights) (r : Std.Usize)
  (sum : Slice (Array Std.U32 256#usize)) :
  Result (Slice (Array Std.U32 256#usize))
  := do
  let i := alloc.vec.Vec.len self.lin
  let count ← i / self.e.m
  let i1 := alloc.vec.Vec.len self.lefts
  let i2 ← 256#usize * i1
  check.prove.Star.steps_loop { start := 0#usize, «end» := i2 } self.lefts «by»
    r sum count

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::side]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.side_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (r : Std.Usize)
  (plain : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec lam.Lam)
  (v2 : alloc.vec.Vec lam.Lam) (sum : alloc.vec.Vec (Array Std.U32 256#usize))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam) × (alloc.vec.Vec lam.Lam) × (alloc.vec.Vec (Array Std.U32
    256#usize))) ((alloc.vec.Vec lam.Lam) × (alloc.vec.Vec lam.Lam) ×
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2, sum))
  | some b =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) sum b
    let l ← lam.Lam.of U32.Insts.Seed_engineLamWord a check.prove.BITS
    let v3 ← alloc.vec.Vec.push v1 l
    let a1 ← lam.zero U32.Insts.Seed_engineLamWord
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) sum b
    let sum1 := index_mut_back a1
    let (a2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) sum1 b
    let s := alloc.vec.Vec.deref plain
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v r
    let s1 := alloc.vec.Vec.deref v4
    let a3 ← check.prove.weighted a2 s s1 b false
    let sum2 := index_mut_back1 a3
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) sum2 b
    let l1 ← lam.Lam.of U32.Insts.Seed_engineLamWord a4 check.prove.BITS
    let v5 ← alloc.vec.Vec.push v2 l1
    ok (cont (iter1, v3, v5, sum2))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::side]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.side_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (r : Std.Usize)
  (v1 : alloc.vec.Vec lam.Lam) (v2 : alloc.vec.Vec lam.Lam)
  (sum : alloc.vec.Vec (Array Std.U32 256#usize))
  (plain : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result ((alloc.vec.Vec lam.Lam) × (alloc.vec.Vec lam.Lam) × (alloc.vec.Vec
    (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, v3, v4, sum1) => check.prove.Star.side_loop0.body v r plain
      iter1 v3 v4 sum1)
    (iter, v1, v2, sum)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::side]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.side_loop1.body
  (v : alloc.vec.Vec lam.Lam) (v1 : alloc.vec.Vec lam.Lam)
  (v2 : alloc.vec.Vec lam.Lam) («over» : lam.Lam) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v3 : alloc.vec.Vec lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    lam.Lam)) (alloc.vec.Vec lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some l =>
    let i ← 256#usize * l
    let i1 ← first + i
    let i2 ← l + 1#usize
    let i3 ← 256#usize * i2
    let i4 ← first + i3
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        lam.Lam) v3 { start := i1, «end» := i4 }
    let s1 ← check.prove.unwind s { z := v, w := v1, powers := v2 } «over»
    let v4 := index_mut_back s1
    ok (cont (iter1, v4))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::side]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.side_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec lam.Lam)
  (v1 : alloc.vec.Vec lam.Lam) (v2 : alloc.vec.Vec lam.Lam) («over» : lam.Lam)
  (v3 : alloc.vec.Vec lam.Lam) (first : Std.Usize) :
  Result (alloc.vec.Vec lam.Lam)
  := do
  loop
    (fun (iter1, v4) => check.prove.Star.side_loop1.body v v1 v2 «over» first
      iter1 v4)
    (iter, v3)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::side]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.side
  (self : check.prove.Star) («by» : check.prove.Weights) («over» : lam.Lam)
  (r : Std.Usize) (pile : check.prove.Pile lam.Lam) :
  Result (check.prove.Pile lam.Lam)
  := do
  let first := alloc.vec.Vec.len pile.x
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U64)) self.rights r
  let i := alloc.vec.Vec.len v
  let len ← i / self.e.m
  let a ← lam.zero U32.Insts.Seed_engineLamWord
  let sum ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      len
  let s := alloc.vec.Vec.deref «by».z
  let plain ← check.prove.narrow s
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
  let s2 ← check.prove.Star.steps self «by» r s1
  let sum1 := deref_mut_back s2
  let (v1, v2, sum2) ←
    check.prove.Star.side_loop0 { start := 0#usize, «end» := len } self.rights
      r pile.x pile.y sum1 plain
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      sum2
  let i1 ← len / 256#usize
  let v3 ←
    check.prove.Star.side_loop1 { start := 0#usize, «end» := i1 } «by».z 
      «by».w «by».powers «over» v1 first
  ok { pile with x := v3, y := v2 }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::weigh]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Star.weigh_loop.body
  (i : Std.Usize) (i1 : Std.U8) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) («over» : lam.Lam)
  (z : alloc.vec.Vec lam.Lam) (w : alloc.vec.Vec lam.Lam)
  (powers : alloc.vec.Vec lam.Lam) (iter : core.ops.range.Range Std.Usize)
  (pile : check.prove.Pile lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Pile
    lam.Lam)) (check.prove.Pile lam.Lam))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pile)
  | some r =>
    let pile1 ←
      check.prove.Star.side
        { e := { m := i, low := i1 }, lin := v, lefts := v1, rights := v2 }
        { z, w, powers } «over» r pile
    ok (cont (iter1, pile1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::weigh]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Star.weigh_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.U8)
  (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.U64)))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (pile : check.prove.Pile lam.Lam) («over» : lam.Lam)
  (z : alloc.vec.Vec lam.Lam) (w : alloc.vec.Vec lam.Lam)
  (powers : alloc.vec.Vec lam.Lam) :
  Result (check.prove.Pile lam.Lam)
  := do
  loop
    (fun (iter1, pile1) => check.prove.Star.weigh_loop.body i i1 v v1 v2 «over» z
      w powers iter1 pile1)
    (iter, pile)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Star}::weigh]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Star.weigh
  (self : check.prove.Star) (coins : mldsa.keccak.Stream)
  (pile : check.prove.Pile lam.Lam) (without : Std.U64) :
  Result (mldsa.keccak.Stream × (check.prove.Pile lam.Lam))
  := do
  let z ← lam.Lam.powers self.e check.prove.BITS
  let i := alloc.vec.Vec.len self.lin
  let count ← i / self.e.m
  let i1 ← core.num.Usize.div_ceil count 256#usize
  let i2 ← 1#usize + i1
  let (coins1, w) ←
    lam.Lam.Insts.Seed_engineCheckWhole.draw_many coins i2 (alloc.vec.Vec.new
      lam.Lam)
  let i3 ← rule.ROW_WEIGHTS
  let b ← rule.off without i3
  let w1 ←
    if b
    then
      do
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          lam.Lam) w { start := 1#usize }
      let l ← lam.Lam.Insts.Seed_engineCheckWhole.node 1#usize
      let s1 ← core.slice.Slice.fill lam.Lam.Insts.CoreCloneClone s l
      ok (index_mut_back s1)
    else ok w
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) w1
      0#usize
  let powers ← check.prove.powers_of l
  let l1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) powers
      256#usize
  let l2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) powers
      0#usize
  let l3 ← lam.Lam.plus l1 l2 check.prove.BITS
  let a ← lam.inverse U64.Insts.Seed_engineLamWord l3 check.prove.BITS
  let «over» ← lam.Lam.of U64.Insts.Seed_engineLamWord a check.prove.BITS
  let l4 ← check.prove.Star.linear self { z, w := w1, powers } pile.z
  let i4 := alloc.vec.Vec.len self.rights
  let pile1 ←
    check.prove.Star.weigh_loop { start := 0#usize, «end» := i4 } self.e.m
      self.e.low self.lin self.lefts self.rights { pile with z := l4 } «over» z
      w1 powers
  ok (coins1, pile1)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::like]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.like
  (self : check.prove.Grid) (b : check.prove.Grid) : Result Bool := do
  let b1 ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize self.sizes
      b.sizes
  if b1
  then
    let b2 ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        core.cmp.PartialEqUsize self.ends b.ends
    if b2
    then
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        core.cmp.PartialEqUsize self.reads b.reads
    else ok false
  else ok false

/-- [seed_engine::check::prove::add_residues]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.add_residues_loop.body
  (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← fp.add i1 i2
    let s ← Slice.update a i i3
    ok (cont (iter1, s))

/-- [seed_engine::check::prove::add_residues]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.add_residues_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => check.prove.add_residues_loop.body b iter1 a1)
    (iter, a)

/-- [seed_engine::check::prove::add_residues]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.add_residues
  (a : Slice Std.U32) (b : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len a
  check.prove.add_residues_loop { start := 0#usize, «end» := i } a b

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::add]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.add
  (self : check.prove.Grid) (b : check.prove.Grid) :
  Result check.prove.Grid
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.left)
  let s1 := alloc.vec.Vec.deref b.left
  let s2 ← check.prove.add_residues s s1
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.right)
  let s4 := alloc.vec.Vec.deref b.right
  let s5 ← check.prove.add_residues s3 s4
  let (s6, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut self.lin)
  let s7 := alloc.vec.Vec.deref b.lin
  let s8 ← check.prove.add_residues s6 s7
  let v := deref_mut_back s2
  let v1 := deref_mut_back1 s5
  let v2 := deref_mut_back2 s8
  ok { self with left := v, right := v1, lin := v2 }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::inner]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.inner
  (self : check.prove.Grid) (shorts : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  match self.ends with
  | none => ok shorts
  | some «at» =>
    let lanes1 ← check.prove.Grid.values self
    let i := alloc.vec.Vec.len lanes1
    let i1 ← «at» + i
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) shorts
        { start := «at», «end» := i1 }
    let s1 := alloc.vec.Vec.deref lanes1
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) lanes1
    ok (index_mut_back s2)

/-- [seed_engine::check::prove::take_residues]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.take_residues_loop.body
  (b : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← fp.sub i1 i2
    let s ← Slice.update a i i3
    ok (cont (iter1, s))

/-- [seed_engine::check::prove::take_residues]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.take_residues_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (b : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, a1) => check.prove.take_residues_loop.body b iter1 a1)
    (iter, a)

/-- [seed_engine::check::prove::take_residues]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.take_residues
  (a : Slice Std.U32) (b : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len a
  check.prove.take_residues_loop { start := 0#usize, «end» := i } a b

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::enter]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.enter
  (self : check.prove.Grid) (shorts : Slice Std.U32) :
  Result check.prove.Grid
  := do
  let (v, o) ←
    match self.ends with
    | none => ok (self.lin, none)
    | some «at» =>
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.lin)
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) shorts
          { start := «at» }
      let s2 ← check.prove.take_residues s s1
      let v1 := deref_mut_back s2
      ok (v1, self.ends)
  match self.reads with
  | none => ok { self with lin := v, ends := o }
  | some «at» =>
    let len := alloc.vec.Vec.len self.right
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.right)
    let i ← «at» + len
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) shorts { start := «at», «end» := i }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let v1 := deref_mut_back s2
    ok { self with right := v1, lin := v, ends := o }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::any]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Grid.any_loop.body
  (lanes1 : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        lanes1 l
    let i1 ← lift (UScalar.cast .U64 i)
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::any]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Grid.any_loop
  (iter : core.ops.range.Range Std.Usize) (lanes1 : alloc.vec.Vec Std.U32)
  (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.Grid.any_loop.body lanes1 iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Grid}::any]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Grid.any (self : check.prove.Grid) : Result Std.U64 := do
  let lanes1 ← check.prove.Grid.values self
  let i := alloc.vec.Vec.len lanes1
  let any ←
    check.prove.Grid.any_loop { start := 0#usize, «end» := i } lanes1 0#u64
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) lanes1
  ok any

/-- [seed_engine::check::prove::joined]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.joined
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (a : Slice T)
  (b : Slice T) (c : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let i3 := Slice.len c
  let i4 ← i2 + i3
  let out := alloc.vec.Vec.with_capacity T i4
  let out1 ← alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out a
  let out2 ←
    alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out1 b
  alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out2 c

/-- [seed_engine::check::prove::constants]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.constants
  {T : Type} (BigInst : check.Big T) (r : check.prove.Rows T) :
  Result store.Data
  := do
  let s := alloc.vec.Vec.deref r.lin
  let s1 := alloc.vec.Vec.deref r.left
  let s2 := alloc.vec.Vec.deref r.right
  let v ← check.prove.joined BigInst.WholeInst.coremarkerCopyInst s s1 s2
  BigInst.WholeInst.wrap v

/-- [seed_engine::check::prove::size]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.size
  {T : Type} (BigInst : check.Big T) (r : check.prove.Rows T) :
  Result (Array Std.Usize 3#usize)
  := do
  let i := alloc.vec.Vec.len r.lin
  let i1 := alloc.vec.Vec.len r.left
  let i2 := alloc.vec.Vec.len r.inputs
  ok (Array.make 3#usize [ i, i1, i2 ])

/-- [seed_engine::check::prove::blocks]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.blocks
  (products : Std.Usize) : Result (alloc.vec.Vec Std.Usize) := do
  if products > 0#usize
  then program.runs.least products 0#usize
  else ok (alloc.vec.Vec.new Std.Usize)

/-- [seed_engine::check::prove::any_k]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.any_k_loop.body
  (x : Slice k.K) (iter : core.ops.range.Range Std.Usize) (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let k1 ← Slice.index_usize x i
    let i1 ← Array.index_usize k1 0#usize
    let k2 ← Slice.index_usize x i
    let i2 ← Array.index_usize k2 1#usize
    let i3 ← lift (i1 ||| i2)
    let k3 ← Slice.index_usize x i
    let i4 ← Array.index_usize k3 2#usize
    let i5 ← lift (i3 ||| i4)
    let k4 ← Slice.index_usize x i
    let i6 ← Array.index_usize k4 3#usize
    let i7 ← lift (i5 ||| i6)
    let any1 ← lift (any ||| i7)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::any_k]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.any_k_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice k.K) (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.any_k_loop.body x iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::any_k]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.any_k (x : Slice k.K) : Result Std.U64 := do
  let i := Slice.len x
  check.prove.any_k_loop { start := 0#usize, «end» := i } x 0#u64

/-- [seed_engine::check::prove::any_f]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.any_f_loop.body
  (x : Slice fq.F) (iter : core.ops.range.Range Std.Usize) (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← i / 11#usize
    let i2 ← i % 11#usize
    let f ← Slice.index_usize x i1
    let i3 ← Array.index_usize f i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let any1 ← lift (any ||| i4)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::any_f]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.any_f_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fq.F) (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.any_f_loop.body x iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::any_f]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.any_f (x : Slice fq.F) : Result Std.U64 := do
  let i := Slice.len x
  let i1 ← i * 11#usize
  check.prove.any_f_loop { start := 0#usize, «end» := i1 } x 0#u64

/-- [seed_engine::check::prove::any_p]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.any_p_loop.body
  (x : Slice fp.P) (iter : core.ops.range.Range Std.Usize) (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← i / fp.DEGREE
    let i2 ← i % fp.DEGREE
    let p ← Slice.index_usize x i1
    let i3 ← Array.index_usize p i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let any1 ← lift (any ||| i4)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::any_p]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.any_p_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice fp.P) (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.any_p_loop.body x iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::any_p]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.any_p (x : Slice fp.P) : Result Std.U64 := do
  let i := Slice.len x
  let i1 ← i * fp.DEGREE
  check.prove.any_p_loop { start := 0#usize, «end» := i1 } x 0#u64

/-- [seed_engine::check::prove::any_l]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.any_l_loop.body
  (x : Slice lam.Lam) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let l ← Slice.index_usize x i1
    let i3 ← Array.index_usize l i2
    let i4 ← gr.mask n
    let i5 ← lift (i3 &&& i4)
    let any1 ← lift (any ||| i5)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::any_l]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.any_l_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice lam.Lam) (n : Std.Usize)
  (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.any_l_loop.body x n iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::any_l]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.any_l
  (x : Slice lam.Lam) (n : Std.Usize) : Result Std.U64 := do
  let i := Slice.len x
  let i1 ← 256#usize * i
  check.prove.any_l_loop { start := 0#usize, «end» := i1 } x n 0#u64

/-- [seed_engine::check::prove::any_large]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.any_large_loop.body
  (x : Slice large.Six) (iter : core.ops.range.Range Std.Usize) (any : Std.U64)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← i / 6#usize
    let i2 ← i % 6#usize
    let s ← Slice.index_usize x i1
    let i3 ← Array.index_usize s i2
    let any1 ← lift (any ||| i3)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::any_large]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.any_large_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice large.Six) (any : Std.U64)
  :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.any_large_loop.body x iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::any_large]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.any_large (x : Slice large.Six) : Result Std.U64 := do
  let i := Slice.len x
  let i1 ← 6#usize * i
  check.prove.any_large_loop { start := 0#usize, «end» := i1 } x 0#u64

/-- [seed_engine::check::prove::{impl core::default::Default for seed_engine::check::prove::Book}::default]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.Insts.CoreDefaultDefault.default
  : Result check.prove.Book := do
  let r ←
    check.prove.Rows.Insts.CoreDefaultDefault.default
      k.K.Insts.CoreDefaultDefault k.K.Insts.ZeroizeDefaultIsZeroes
  let r1 ←
    check.prove.Rows.Insts.CoreDefaultDefault.default
      fq.F.Insts.CoreDefaultDefault fq.F.Insts.ZeroizeDefaultIsZeroes
  let r2 ←
    check.prove.Rows.Insts.CoreDefaultDefault.default
      fp.P.Insts.CoreDefaultDefault fp.P.Insts.ZeroizeDefaultIsZeroes
  let r3 ←
    check.prove.Rows.Insts.CoreDefaultDefault.default
      lam.Lam.Insts.CoreDefaultDefault lam.Lam.Insts.ZeroizeDefaultIsZeroes
  let r4 ←
    check.prove.Rows.Insts.CoreDefaultDefault.default
      lam.Lam.Insts.CoreDefaultDefault lam.Lam.Insts.ZeroizeDefaultIsZeroes
  let r5 ←
    check.prove.Rows.Insts.CoreDefaultDefault.default
      large.Six.Insts.CoreDefaultDefault large.Six.Insts.ZeroizeDefaultIsZeroes
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default check.prove.Star
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default check.prove.Grid
  let v2 ←
    alloc.vec.Vec.Insts.CoreDefaultDefault.default (Std.Usize × Std.Usize ×
      Std.U32)
  ok
    {
      k := r,
      f := r1,
      p := r2,
      a := r3,
      b := r4,
      g := r5,
      stars := v,
      grids := v1,
      shorts := (core.default.DefaultUsize.default),
      spent := v2
    }

/-- Trait implementation: [seed_engine::check::prove::{impl core::default::Default for seed_engine::check::prove::Book}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Book.Insts.CoreDefaultDefault : core.default.Default
  check.prove.Book := {
  default := check.prove.Book.Insts.CoreDefaultDefault.default
}

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::sizes]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.sizes_loop0.body
  (v : alloc.vec.Vec check.prove.Star) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.Usize 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize)) (Array Std.Usize 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let i1 := alloc.vec.Vec.len s.lin
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let i2 ← i1 / s1.e.m
    let i3 ← Array.index_usize a 0#usize
    let i4 ← i3 + i2
    let a1 ← Array.update a 0#usize i4
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let i5 ← check.prove.Star.products s2
    let i6 ← Array.index_usize a1 1#usize
    let i7 ← i6 + i5
    let a2 ← Array.update a1 1#usize i7
    ok (cont (iter1, a2))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::sizes]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.sizes_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Star)
  (a : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 3#usize)
  := do
  loop
    (fun (iter1, a1) => check.prove.Book.sizes_loop0.body v iter1 a1)
    (iter, a)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::sizes]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.sizes_loop1.body
  (v : alloc.vec.Vec check.prove.Grid) (iter : core.ops.range.Range Std.Usize)
  (p : Array Std.Usize 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    3#usize)) (Array Std.Usize 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let i1 := alloc.vec.Vec.len g.lin
    let i2 ← Array.index_usize p 0#usize
    let i3 ← i2 + i1
    let p1 ← Array.update p 0#usize i3
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let i4 ← Array.index_usize g1.sizes 0#usize
    let g2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let i5 ← Array.index_usize g2.sizes 3#usize
    let i6 ← i4 * i5
    let i7 ← Array.index_usize p1 1#usize
    let i8 ← i7 + i6
    let a ← Array.update p1 1#usize i8
    ok (cont (iter1, a))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::sizes]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.sizes_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (p : Array Std.Usize 3#usize) :
  Result (Array Std.Usize 3#usize)
  := do
  loop
    (fun (iter1, p1) => check.prove.Book.sizes_loop1.body v iter1 p1)
    (iter, p)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::sizes]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.sizes
  (self : check.prove.Book) :
  Result (Array (Array Std.Usize 3#usize) 6#usize)
  := do
  let p ← check.prove.size fp.P.Insts.Seed_engineCheckBig self.p
  let a ← check.prove.size lam.Lam.Insts.Seed_engineCheckBig self.a
  let i := alloc.vec.Vec.len self.stars
  let a1 ←
    check.prove.Book.sizes_loop0 { start := 0#usize, «end» := i } self.stars a
  let i1 := alloc.vec.Vec.len self.grids
  let p1 ←
    check.prove.Book.sizes_loop1 { start := 0#usize, «end» := i1 } self.grids p
  let a2 ← check.prove.size k.K.Insts.Seed_engineCheckBig self.k
  let a3 ← check.prove.size fq.F.Insts.Seed_engineCheckBig self.f
  let a4 ← check.prove.size lam.Lam.Insts.Seed_engineCheckBig self.b
  let a5 ← check.prove.size large.Six.Insts.Seed_engineCheckBig self.g
  ok (Array.make 6#usize [ a2, a3, p1, a1, a4, a5 ])

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::blocks]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.blocks
  (self : check.prove.Book) :
  Result (Array (alloc.vec.Vec Std.Usize) 6#usize)
  := do
  let a ← check.prove.Book.sizes self
  let k1 ← Array.index_usize a 0#usize
  let f ← Array.index_usize a 1#usize
  let p ← Array.index_usize a 2#usize
  let a1 ← Array.index_usize a 3#usize
  let b ← Array.index_usize a 4#usize
  let g ← Array.index_usize a 5#usize
  let i ← Array.index_usize k1 1#usize
  let v ← check.prove.blocks i
  let i1 ← Array.index_usize f 1#usize
  let v1 ← check.prove.blocks i1
  let i2 ← Array.index_usize p 1#usize
  let v2 ← check.prove.blocks i2
  let i3 ← Array.index_usize a1 1#usize
  let v3 ← check.prove.blocks i3
  let i4 ← Array.index_usize b 1#usize
  let v4 ← check.prove.blocks i4
  let i5 ← Array.index_usize g 1#usize
  let v5 ← check.prove.blocks i5
  ok (Array.make 6#usize [ v, v1, v2, v3, v4, v5 ])

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::ends_like]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.ends_like
  (self : check.prove.Book) (b : check.prove.Book) : Result Bool := do
  let b1 ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.k.ends
      b.k.ends
  let b2 ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.f.ends
      b.f.ends
  let b3 ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.p.ends
      b.p.ends
  let b4 ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.a.ends
      b.a.ends
  let b5 ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.b.ends
      b.b.ends
  let b6 ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize self.g.ends
      b.g.ends
  ok (((((b1 && b2) && b3) && b4) && b5) && b6)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::like]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.like_loop0.body
  (v : alloc.vec.Vec check.prove.Star) (v1 : alloc.vec.Vec check.prove.Star)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v1 i
    let b ← check.prove.Star.like s s1
    ok (cont (iter1, good && b))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::like]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.like_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Star)
  (v1 : alloc.vec.Vec check.prove.Star) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => check.prove.Book.like_loop0.body v v1 iter1 good1)
    (iter, good)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::like]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.like_loop1.body
  (v : alloc.vec.Vec check.prove.Grid) (v1 : alloc.vec.Vec check.prove.Grid)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v1 i
    let b ← check.prove.Grid.like g g1
    ok (cont (iter1, good && b))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::like]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.like_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (v1 : alloc.vec.Vec check.prove.Grid) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => check.prove.Book.like_loop1.body v v1 iter1 good1)
    (iter, good)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::like]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.like
  (self : check.prove.Book) (b : check.prove.Book) : Result Bool := do
  let a ← check.prove.Book.sizes self
  let a1 ← check.prove.Book.sizes b
  let b1 ←
    core.array.equality.PartialEqArray.eq (Array.Insts.CoreCmpPartialEqArray
      3#usize core.cmp.PartialEqUsize) a a1
  let b2 ←
    alloc.vec.partial_eq.PartialEqVec.eq
      (TupleVUT.Insts.CoreCmpPartialEqTupleVUT core.cmp.PartialEqUsize
      core.cmp.PartialEqUsize core.cmp.PartialEqU32) self.spent b.spent
  let b3 ← check.prove.Book.ends_like self b
  let i := alloc.vec.Vec.len self.grids
  let i1 := alloc.vec.Vec.len b.grids
  let i2 := alloc.vec.Vec.len self.stars
  let i3 := alloc.vec.Vec.len b.stars
  let (good, i4) ←
    if (((b1 && (self.shorts = b.shorts)) && b2) && b3) && ((i = i1) && (i2 =
      i3))
    then let i5 := alloc.vec.Vec.len self.stars
         ok (true, i5)
    else ok (false, 0#usize)
  let good1 ←
    check.prove.Book.like_loop0 { start := 0#usize, «end» := i4 } self.stars
      b.stars good
  let i5 ← if good1
           then ok (alloc.vec.Vec.len self.grids)
           else ok 0#usize
  check.prove.Book.like_loop1 { start := 0#usize, «end» := i5 } self.grids
    b.grids good1

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::add]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.add_loop0.body
  (v : alloc.vec.Vec check.prove.Star) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec check.prove.Star) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.prove.Star)) (alloc.vec.Vec check.prove.Star))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v1 i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let s2 ← check.prove.Star.add s s1
    let v2 := index_mut_back s2
    ok (cont (iter1, v2))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::add]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.add_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Star)
  (v1 : alloc.vec.Vec check.prove.Star) :
  Result (alloc.vec.Vec check.prove.Star)
  := do
  loop
    (fun (iter1, v2) => check.prove.Book.add_loop0.body v1 iter1 v2)
    (iter, v)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::add]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.add_loop1.body
  (v : alloc.vec.Vec check.prove.Grid) (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec check.prove.Grid) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.prove.Grid)) (alloc.vec.Vec check.prove.Grid))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let (g, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v1 i
    let g1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let g2 ← check.prove.Grid.add g g1
    let v2 := index_mut_back g2
    ok (cont (iter1, v2))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::add]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.add_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (v1 : alloc.vec.Vec check.prove.Grid) :
  Result (alloc.vec.Vec check.prove.Grid)
  := do
  loop
    (fun (iter1, v2) => check.prove.Book.add_loop1.body v1 iter1 v2)
    (iter, v)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::add]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.add
  (self : check.prove.Book) (b : check.prove.Book) :
  Result check.prove.Book
  := do
  let r ← check.prove.add k.K.Insts.Seed_engineCheckBig self.k b.k
  let r1 ← check.prove.add fq.F.Insts.Seed_engineCheckBig self.f b.f
  let r2 ← check.prove.add fp.P.Insts.Seed_engineCheckBig self.p b.p
  let r3 ← check.prove.add lam.Lam.Insts.Seed_engineCheckBig self.a b.a
  let r4 ← check.prove.add lam.Lam.Insts.Seed_engineCheckBig self.b b.b
  let r5 ← check.prove.add large.Six.Insts.Seed_engineCheckBig self.g b.g
  let i := alloc.vec.Vec.len self.stars
  let v ←
    check.prove.Book.add_loop0 { start := 0#usize, «end» := i } self.stars
      b.stars
  let i1 := alloc.vec.Vec.len self.grids
  let v1 ←
    check.prove.Book.add_loop1 { start := 0#usize, «end» := i1 } self.grids
      b.grids
  ok
    {
      self
        with
        k := r,
        f := r1,
        p := r2,
        a := r3,
        b := r4,
        g := r5,
        stars := v,
        grids := v1
    }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::constants]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.constants_loop0.body
  (v : alloc.vec.Vec check.prove.Grid) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (program.Ring × store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Ring × store.Data))) (alloc.vec.Vec (program.Ring × store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let s := alloc.vec.Vec.deref g.lin
    let s1 := alloc.vec.Vec.deref g.left
    let s2 := alloc.vec.Vec.deref g.right
    let v1 ← check.prove.joined core.marker.CopyU32 s s1 s2
    let out1 ←
      alloc.vec.Vec.push out (program.Ring.Short, store.Data.Residues v1)
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::constants]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.constants_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (out : alloc.vec.Vec (program.Ring × store.Data)) :
  Result (alloc.vec.Vec (program.Ring × store.Data))
  := do
  loop
    (fun (iter1, out1) => check.prove.Book.constants_loop0.body v iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::constants]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.constants_loop1.body
  (v : alloc.vec.Vec check.prove.Star) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (program.Ring × store.Data)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (program.Ring × store.Data))) (alloc.vec.Vec (program.Ring × store.Data)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let v1 ← check.prove.Star.constants s
    let out1 ←
      alloc.vec.Vec.push out (program.Ring.Z 17#usize, store.Data.Wide v1)
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::constants]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.constants_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Star)
  (out : alloc.vec.Vec (program.Ring × store.Data)) :
  Result (alloc.vec.Vec (program.Ring × store.Data))
  := do
  loop
    (fun (iter1, out1) => check.prove.Book.constants_loop1.body v iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::constants]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.constants
  (self : check.prove.Book) :
  Result (alloc.vec.Vec (program.Ring × store.Data))
  := do
  let d ← check.prove.constants k.K.Insts.Seed_engineCheckBig self.k
  let d1 ← check.prove.constants fq.F.Insts.Seed_engineCheckBig self.f
  let d2 ← check.prove.constants fp.P.Insts.Seed_engineCheckBig self.p
  let y ←
    lift (Std.Array.to_slice
      (Array.make 3#usize [
         (program.Ring.K, d), (program.Ring.F, d1), (program.Ring.P26, d2)
         ] : Array (program.Ring × store.Data) 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i := alloc.vec.Vec.len self.grids
  let out ←
    check.prove.Book.constants_loop0 { start := 0#usize, «end» := i }
      self.grids ret
  let r ← Array.index_usize check.prove.RINGS 3#usize
  let d3 ← check.prove.constants lam.Lam.Insts.Seed_engineCheckBig self.a
  let out1 ← alloc.vec.Vec.push out (r, d3)
  let r1 ← Array.index_usize check.prove.RINGS 4#usize
  let d4 ← check.prove.constants lam.Lam.Insts.Seed_engineCheckBig self.b
  let out2 ← alloc.vec.Vec.push out1 (r1, d4)
  let r2 ← Array.index_usize check.prove.RINGS 5#usize
  let d5 ← check.prove.constants large.Six.Insts.Seed_engineCheckBig self.g
  let out3 ← alloc.vec.Vec.push out2 (r2, d5)
  let i1 := alloc.vec.Vec.len self.stars
  check.prove.Book.constants_loop1 { start := 0#usize, «end» := i1 } 
    self.stars out3

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::inner]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.inner_loop.body
  (v : alloc.vec.Vec check.prove.Grid) (iter : core.ops.range.Range Std.Usize)
  (shorts : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shorts)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut shorts)
    let s1 ← check.prove.Grid.inner g s
    let shorts1 := deref_mut_back s1
    ok (cont (iter1, shorts1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::inner]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.inner_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (shorts : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, shorts1) => check.prove.Book.inner_loop.body v iter1 shorts1)
    (iter, shorts)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::inner]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.inner
  (self : check.prove.Book) : Result (Array store.Data 7#usize) := do
  let shorts ← alloc.vec.from_elem core.clone.CloneU32 0#u32 self.shorts
  let i := alloc.vec.Vec.len self.grids
  let shorts1 ←
    check.prove.Book.inner_loop { start := 0#usize, «end» := i } self.grids
      shorts
  let a ← check.prove.inner lam.Lam.Insts.Seed_engineCheckBig self.a
  let b ← check.prove.inner lam.Lam.Insts.Seed_engineCheckBig self.b
  let g ← check.prove.inner large.Six.Insts.Seed_engineCheckBig self.g
  let d ← check.prove.inner k.K.Insts.Seed_engineCheckBig self.k
  let d1 ← check.prove.inner fq.F.Insts.Seed_engineCheckBig self.f
  let d2 ← check.prove.inner fp.P.Insts.Seed_engineCheckBig self.p
  ok (Array.make 7#usize [ store.Data.Residues shorts1, d, d1, d2, a, b, g ])

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::enter]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.enter_loop0.body
  (shorts : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec check.prove.Grid) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    check.prove.Grid)) (alloc.vec.Vec check.prove.Grid))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let (g, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let g1 ← check.prove.Grid.enter g shorts
    let v1 := index_mut_back g1
    ok (cont (iter1, v1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::enter]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.enter_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (shorts : Slice Std.U32) :
  Result (alloc.vec.Vec check.prove.Grid)
  := do
  loop
    (fun (iter1, v1) => check.prove.Book.enter_loop0.body shorts iter1 v1)
    (iter, v)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::enter]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.enter_loop1.body
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (shorts : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (r : check.prove.Rows fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows
    fp.P)) (check.prove.Rows fp.P))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let (row, «at», factor) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize × Std.U32)) v i
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) 
        r.lin row
    let i1 ← Array.index_usize p 0#usize
    let i2 ← Slice.index_usize shorts «at»
    let i3 ← fp.mul i2 factor
    let i4 ← fp.add i1 i3
    let (p1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.P)
        r.lin row
    let a ← Array.update p1 0#usize i4
    let v1 := index_mut_back a
    ok (cont (iter1, { r with lin := v1 }))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::enter]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.enter_loop1
  (iter : core.ops.range.Range Std.Usize) (r : check.prove.Rows fp.P)
  (v : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32))
  (shorts : Slice Std.U32) :
  Result (check.prove.Rows fp.P)
  := do
  loop
    (fun (iter1, r1) => check.prove.Book.enter_loop1.body v shorts iter1 r1)
    (iter, r)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::enter]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.enter
  (self : check.prove.Book) (inputs : Slice store.Data) :
  Result check.prove.Book
  := do
  let d ← Slice.index_usize inputs 0#usize
  let shorts ← store.Data.residues d
  let i := alloc.vec.Vec.len self.grids
  let v ←
    check.prove.Book.enter_loop0 { start := 0#usize, «end» := i } self.grids
      shorts
  let i1 := alloc.vec.Vec.len self.spent
  let r ←
    check.prove.Book.enter_loop1 { start := 0#usize, «end» := i1 } self.p
      self.spent shorts
  let d1 ← Slice.index_usize inputs 1#usize
  let r1 ← check.prove.enter k.K.Insts.Seed_engineCheckBig self.k d1
  let d2 ← Slice.index_usize inputs 2#usize
  let r2 ← check.prove.enter fq.F.Insts.Seed_engineCheckBig self.f d2
  let d3 ← Slice.index_usize inputs 3#usize
  let r3 ← check.prove.enter fp.P.Insts.Seed_engineCheckBig r d3
  let d4 ← Slice.index_usize inputs 4#usize
  let r4 ← check.prove.enter lam.Lam.Insts.Seed_engineCheckBig self.a d4
  let d5 ← Slice.index_usize inputs 5#usize
  let r5 ← check.prove.enter lam.Lam.Insts.Seed_engineCheckBig self.b d5
  let d6 ← Slice.index_usize inputs 6#usize
  let r6 ← check.prove.enter large.Six.Insts.Seed_engineCheckBig self.g d6
  ok
    {
      self
        with
        k := r1, f := r2, p := r3, a := r4, b := r5, g := r6, grids := v
    }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::holds]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.holds_loop0.body
  (v : alloc.vec.Vec check.prove.Star) (iter : core.ops.range.Range Std.Usize)
  (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let i1 ← check.prove.Star.any s
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::holds]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.holds_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Star)
  (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.Book.holds_loop0.body v iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::holds]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.holds_loop1.body
  (v : alloc.vec.Vec check.prove.Grid) (iter : core.ops.range.Range Std.Usize)
  (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let i1 ← check.prove.Grid.any g
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, any1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::holds]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.holds_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => check.prove.Book.holds_loop1.body v iter1 any1)
    (iter, any)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::holds]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.holds (self : check.prove.Book) : Result Bool := do
  let d ← check.prove.values k.K.Insts.Seed_engineCheckBig self.k
  let s ← store.Data.k d
  let i ← check.prove.any_k s
  let d1 ← check.prove.values fq.F.Insts.Seed_engineCheckBig self.f
  let s1 ← store.Data.f d1
  let i1 ← check.prove.any_f s1
  let i2 ← lift (i ||| i1)
  let d2 ← check.prove.values fp.P.Insts.Seed_engineCheckBig self.p
  let s2 ← store.Data.p d2
  let i3 ← check.prove.any_p s2
  let any ← lift (i2 ||| i3)
  let d3 ← check.prove.values lam.Lam.Insts.Seed_engineCheckBig self.a
  let s3 ← store.Data.l d3
  let i4 ← check.prove.any_l s3 17#usize
  let d4 ← check.prove.values lam.Lam.Insts.Seed_engineCheckBig self.b
  let s4 ← store.Data.l d4
  let i5 ← check.prove.any_l s4 22#usize
  let i6 ← lift (i4 ||| i5)
  let any1 ← lift (any ||| i6)
  let d5 ← check.prove.values large.Six.Insts.Seed_engineCheckBig self.g
  let s5 ← store.Data.large d5
  let i7 ← check.prove.any_large s5
  let any2 ← lift (any1 ||| i7)
  let i8 := alloc.vec.Vec.len self.stars
  let any3 ←
    check.prove.Book.holds_loop0 { start := 0#usize, «end» := i8 } self.stars
      any2
  let i9 := alloc.vec.Vec.len self.grids
  let any4 ←
    check.prove.Book.holds_loop1 { start := 0#usize, «end» := i9 } self.grids
      any3
  let i10 ← core.num.U64.wrapping_neg any4
  let i11 ← lift (any4 ||| i10)
  let i12 ← i11 >>> 63#i32
  let i13 ← lift (UScalar.cast .U32 i12)
  let i14 ← ct.open core.marker.CopyU32 i13
  ok (i14 = 0#u32)

/-- [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Pile<T>}::drop]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Pile.Insts.CoreOpsDropDrop.drop
  {T : Type} (BigInst : check.Big T) (self : check.prove.Pile T) :
  Result (check.prove.Pile T)
  := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) self.y
  let t ←
    zeroize.Zeroize.Blanket.zeroize
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst self.z
  ok { x := v, y := v1, z := t }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::end]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Pile.end
  {T : Type} (BigInst : check.Big T) (self : check.prove.Pile T)
  (last : store.Data) :
  Result (check.prove.Pile T)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.x
  if b
  then ok self
  else
    let s ← BigInst.WholeInst.of last
    let t ← Slice.index_usize s 0#usize
    let v ← alloc.vec.Vec.push self.x t
    let t1 ←
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let v1 ← alloc.vec.Vec.push self.y t1
    ok { self with x := v, y := v1 }

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::of]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.of_loop0_loop0.body
  {T : Type} (BigInst : check.Big T) (v : alloc.vec.Vec T)
  (w : alloc.vec.Vec T) (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some t =>
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) w i
    let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v t
    let t3 ← BigInst.WholeInst.times t1 t2
    let x1 ← alloc.vec.Vec.push x t3
    ok (cont (iter1, x1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::of]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.of_loop0_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec T) (w : alloc.vec.Vec T) (x : alloc.vec.Vec T)
  (i : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, x1) => check.prove.Pile.of_loop0_loop0.body BigInst v w i
      iter1 x1)
    (iter, x)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::of]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.of_loop0.body
  {T : Type} (BigInst : check.Big T) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec T) (w : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec T)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T) ×
    Std.Usize) (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let x1 ←
      check.prove.Pile.of_loop0_loop0 BigInst { start := «at», «end» := i1 } v1
        w x i
    let at1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    ok (cont (iter1, x1, at1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::of]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.of_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec T) (w : alloc.vec.Vec T)
  (x : alloc.vec.Vec T) («at» : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, x1, at1) => check.prove.Pile.of_loop0.body BigInst v v1 w
      iter1 x1 at1)
    (iter, x, «at»)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::of]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Pile.of
  {T : Type} (BigInst : check.Big T) (r : check.prove.Rows T)
  (room : Std.Usize) (coins : mldsa.keccak.Stream) (without : Std.U64) :
  Result ((check.prove.Pile T) × mldsa.keccak.Stream)
  := do
  let i ← room + 1#usize
  let x := alloc.vec.Vec.with_capacity T i
  let i1 ← room + 1#usize
  let y := alloc.vec.Vec.with_capacity T i1
  let i2 := alloc.vec.Vec.len r.lin
  let (coins1, w) ← BigInst.WholeInst.draw_many coins i2 (alloc.vec.Vec.new T)
  let i3 ← rule.ROW_WEIGHTS
  let b ← rule.off without i3
  let w1 ←
    if b
    then
      do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
      let t ← BigInst.WholeInst.node 1#usize
      let s1 ←
        core.slice.Slice.fill BigInst.WholeInst.coremarkerCopyInst.cloneInst s
          t
      ok (deref_mut_back s1)
    else ok w
  let i4 := alloc.vec.Vec.len r.lin
  let x1 ←
    check.prove.Pile.of_loop0 BigInst { start := 0#usize, «end» := i4 } 
      r.ends r.left w1 x 0#usize
  let s := alloc.vec.Vec.deref r.right
  let y1 ←
    alloc.vec.Vec.extend_from_slice
      BigInst.WholeInst.coremarkerCopyInst.cloneInst y s
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let s1 := alloc.vec.Vec.deref w1
  let s2 := alloc.vec.Vec.deref r.lin
  let t1 ← BigInst.WholeInst.dot s1 s2
  let t2 ← BigInst.WholeInst.minus t t1
  ok ({ x := x1, y := y1, z := t2 }, coins1)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::weigh]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.weigh_loop0.body
  (v : alloc.vec.Vec check.prove.Grid) (iter : core.ops.range.Range Std.Usize)
  (coins : mldsa.keccak.Stream) (p : check.prove.Pile fp.P) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (check.prove.Pile fp.P)) (mldsa.keccak.Stream × (check.prove.Pile fp.P)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, p))
  | some i =>
    let g ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Grid) v i
    let (coins1, p1) ← check.prove.Grid.weigh g coins p
    ok (cont (iter1, coins1, p1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::weigh]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Grid)
  (coins : mldsa.keccak.Stream) (p : check.prove.Pile fp.P) :
  Result (mldsa.keccak.Stream × (check.prove.Pile fp.P))
  := do
  loop
    (fun (iter1, coins1, p1) => check.prove.Book.weigh_loop0.body v iter1
      coins1 p1)
    (iter, coins, p)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::weigh]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Book.weigh_loop1.body
  (v : alloc.vec.Vec check.prove.Star) (without : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (coins : mldsa.keccak.Stream)
  (a : check.prove.Pile lam.Lam) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (check.prove.Pile lam.Lam)) (mldsa.keccak.Stream × (check.prove.Pile
    lam.Lam)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coins, a))
  | some i =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        check.prove.Star) v i
    let (coins1, a1) ← check.prove.Star.weigh s coins a without
    ok (cont (iter1, coins1, a1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::weigh]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Book.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec check.prove.Star)
  (coins : mldsa.keccak.Stream) (without : Std.U64)
  (a : check.prove.Pile lam.Lam) :
  Result (mldsa.keccak.Stream × (check.prove.Pile lam.Lam))
  := do
  loop
    (fun (iter1, coins1, a1) => check.prove.Book.weigh_loop1.body v without
      iter1 coins1 a1)
    (iter, coins, a)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::weigh]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.weigh
  (self : check.prove.Book) (coins : mldsa.keccak.Stream)
  (last : Array store.Data 6#usize) (without : Std.U64) :
  Result (check.prove.Piles × mldsa.keccak.Stream)
  := do
  let room ← check.prove.Book.sizes self
  let a ← Array.index_usize room 0#usize
  let i ← Array.index_usize a 1#usize
  let (k1, coins1) ←
    check.prove.Pile.of k.K.Insts.Seed_engineCheckBig self.k i coins without
  let a1 ← Array.index_usize room 1#usize
  let i1 ← Array.index_usize a1 1#usize
  let (f, coins2) ←
    check.prove.Pile.of fq.F.Insts.Seed_engineCheckBig self.f i1 coins1 without
  let a2 ← Array.index_usize room 2#usize
  let i2 ← Array.index_usize a2 1#usize
  let (p, coins3) ←
    check.prove.Pile.of fp.P.Insts.Seed_engineCheckBig self.p i2 coins2 without
  let i3 := alloc.vec.Vec.len self.grids
  let (coins4, p1) ←
    check.prove.Book.weigh_loop0 { start := 0#usize, «end» := i3 } self.grids
      coins3 p
  let a3 ← Array.index_usize room 3#usize
  let i4 ← Array.index_usize a3 1#usize
  let (a4, coins5) ←
    check.prove.Pile.of lam.Lam.Insts.Seed_engineCheckBig self.a i4 coins4
      without
  let i5 := alloc.vec.Vec.len self.stars
  let (coins6, a5) ←
    check.prove.Book.weigh_loop1 { start := 0#usize, «end» := i5 } self.stars
      coins5 without a4
  let a6 ← Array.index_usize room 4#usize
  let i6 ← Array.index_usize a6 1#usize
  let (b, coins7) ←
    check.prove.Pile.of lam.Lam.Insts.Seed_engineCheckBig self.b i6 coins6
      without
  let a7 ← Array.index_usize room 5#usize
  let i7 ← Array.index_usize a7 1#usize
  let (g, coins8) ←
    check.prove.Pile.of large.Six.Insts.Seed_engineCheckBig self.g i7 coins7
      without
  let d ← Array.index_usize last 0#usize
  let k2 ← check.prove.Pile.end k.K.Insts.Seed_engineCheckBig k1 d
  let d1 ← Array.index_usize last 1#usize
  let f1 ← check.prove.Pile.end fq.F.Insts.Seed_engineCheckBig f d1
  let d2 ← Array.index_usize last 2#usize
  let p2 ← check.prove.Pile.end fp.P.Insts.Seed_engineCheckBig p1 d2
  let d3 ← Array.index_usize last 3#usize
  let a8 ← check.prove.Pile.end lam.Lam.Insts.Seed_engineCheckBig a5 d3
  let d4 ← Array.index_usize last 4#usize
  let b1 ← check.prove.Pile.end lam.Lam.Insts.Seed_engineCheckBig b d4
  let d5 ← Array.index_usize last 5#usize
  let g1 ← check.prove.Pile.end large.Six.Insts.Seed_engineCheckBig g d5
  ok ({ k := k2, f := f1, p := p2, a := a8, b := b1, g := g1 }, coins8)

/-- Trait implementation: [seed_engine::check::prove::{impl core::ops::drop::Drop for seed_engine::check::prove::Pile<T>}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Pile.Insts.CoreOpsDropDrop {T : Type} (BigInst : check.Big T) :
  core.ops.drop.Drop (check.prove.Pile T) := {
  drop := check.prove.Pile.Insts.CoreOpsDropDrop.drop BigInst
}

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.values_loop0_loop0.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some n =>
    let i ← m * b
    let i1 ← i + n
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i1
    let i2 ← m * b
    let i3 ← i2 + m
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i3
    let t2 ← BigInst.WholeInst.minus t t1
    let i4 ← n * b
    let i5 ← i4 + n
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i5
    let t4 ← BigInst.WholeInst.minus t2 t3
    let i6 ← m * b
    let i7 ← i6 + n
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) sums i7
    let sums1 := index_mut_back t4
    ok (cont (iter1, sums1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.values_loop0_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (sums : alloc.vec.Vec T) (m : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, sums1) => check.prove.Pile.values_loop0_loop0.body BigInst b m
      iter1 sums1)
    (iter, sums)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.values_loop0.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some m =>
    let i ← m + 1#usize
    let sums1 ←
      check.prove.Pile.values_loop0_loop0 BigInst { start := i, «end» := b } b
        sums m
    ok (cont (iter1, sums1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.values_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (sums : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, sums1) => check.prove.Pile.values_loop0.body BigInst b iter1
      sums1)
    (iter, sums)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop body 2:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.values_loop1.body
  {T : Type} (b : Std.Usize) (sums : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let i ← m * b
    let i1 ← i + m
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) sums i1
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop 2:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.values_loop1
  {T : Type} (iter : core.ops.range.Range Std.Usize) (b : Std.Usize)
  (sums : alloc.vec.Vec T) (out : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, out1) => check.prove.Pile.values_loop1.body b sums iter1 out1)
    (iter, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop body 4:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.values_loop2_loop0.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize) (sums : alloc.vec.Vec T)
  («at» : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (inner : Array T 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array T 8#usize))
    (Array T 8#usize))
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
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice T) sums
        { start := i, «end» := i2 }
    let t ← BigInst.WholeInst.dot s s1
    let a ← Array.update inner m t
    ok (cont (iter1, a))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop 4:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.values_loop2_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (sums : alloc.vec.Vec T) (inner : Array T 8#usize)
  («at» : alloc.vec.Vec T) :
  Result (Array T 8#usize)
  := do
  loop
    (fun (iter1, inner1) => check.prove.Pile.values_loop2_loop0.body BigInst b
      sums «at» iter1 inner1)
    (iter, inner)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop body 3:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.values_loop2.body
  {T : Type} (BigInst : check.Big T) (b : Std.Usize) (sums : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (inner : Array T 8#usize)
  (out : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array T 8#usize) ×
    (alloc.vec.Vec T)) ((Array T 8#usize) × (alloc.vec.Vec T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (inner, out))
  | some node =>
    let t ← BigInst.WholeInst.node node
    let «at» ← BigInst.WholeInst.basis b t
    let inner1 ←
      check.prove.Pile.values_loop2_loop0 BigInst
        { start := 0#usize, «end» := b } b sums inner «at»
    let s := alloc.vec.Vec.deref «at»
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) inner1 { «end» := b }
    let t1 ← BigInst.WholeInst.dot s s1
    let out1 ← alloc.vec.Vec.push out t1
    ok (cont (iter1, inner1, out1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]: loop 3:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.values_loop2
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (b : Std.Usize) (sums : alloc.vec.Vec T) (inner : Array T 8#usize)
  (out : alloc.vec.Vec T) :
  Result ((Array T 8#usize) × (alloc.vec.Vec T))
  := do
  loop
    (fun (iter1, inner1, out1) => check.prove.Pile.values_loop2.body BigInst b
      sums iter1 inner1 out1)
    (iter, inner, out)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::values]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Pile.values
  {T : Type} (BigInst : check.Big T) (self : check.prove.Pile T)
  (b : Std.Usize) :
  Result store.Data
  := do
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i ← b * b
  let sums ←
    alloc.vec.from_elem BigInst.WholeInst.coremarkerCopyInst.cloneInst t i
  let t1 ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let inner := Array.repeat 8#usize t1
  let s := alloc.vec.Vec.deref self.x
  let s1 := alloc.vec.Vec.deref self.y
  let i1 := alloc.vec.Vec.len self.x
  let i2 ← core.num.Usize.div_ceil i1 b
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
  let s3 ← BigInst.pairs s s1 b i2 s2
  let sums1 := deref_mut_back s3
  let sums2 ←
    check.prove.Pile.values_loop0 BigInst { start := 0#usize, «end» := b } b
      sums1
  let i3 ← 2#usize * b
  let i4 ← i3 - 2#usize
  let out := alloc.vec.Vec.with_capacity T i4
  let out1 ←
    check.prove.Pile.values_loop1 { start := 1#usize, «end» := b } b sums2 out
  let i5 ← 2#usize * b
  let i6 ← i5 - 1#usize
  let (inner1, out2) ←
    check.prove.Pile.values_loop2 BigInst { start := b, «end» := i6 } b sums2
      inner out1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) sums2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) inner1
  BigInst.WholeInst.wrap out2

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::fold]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.Pile.fold_loop.body
  {T : Type} (BigInst : check.Big T) (kept : Slice T)
  (iter : core.ops.range.Range Std.Usize) (first : T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × T) T)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done first)
  | some m =>
    let i ← m - 1#usize
    let t ← Slice.index_usize kept i
    let first1 ← BigInst.WholeInst.minus first t
    ok (cont (iter1, first1))

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::fold]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.Pile.fold_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (kept : Slice T) (first : T) :
  Result T
  := do
  loop
    (fun (iter1, first1) => check.prove.Pile.fold_loop.body BigInst kept iter1
      first1)
    (iter, first)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::fold]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Pile.fold
  {T : Type} (BigInst : check.Big T) (self : check.prove.Pile T)
  (kept : store.Data) (coins : mldsa.keccak.Stream) :
  Result (Bool × (check.prove.Pile T) × mldsa.keccak.Stream)
  := do
  let kept1 ← BigInst.WholeInst.of kept
  let (coins1, coin) ←
    BigInst.WholeInst.draw_many coins 1#usize (alloc.vec.Vec.new T)
  let i := Slice.len kept1
  let i1 ← i / 2#usize
  let b ← i1 + 1#usize
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) coin 0#usize
  let b1 ← BigInst.WholeInst.is_node t
  if b1
  then ok (false, self, coins1)
  else
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) coin
        0#usize
    let near ← BigInst.WholeInst.basis b t1
    let i2 ← 2#usize * b
    let i3 ← i2 - 1#usize
    let t2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) coin
        0#usize
    let far ← BigInst.WholeInst.basis i3 t2
    let first ←
      check.prove.Pile.fold_loop BigInst { start := 1#usize, «end» := b } kept1
        self.z
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) far 0#usize
    let t4 ← BigInst.WholeInst.times t3 first
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T)
        far { start := 1#usize }
    let t5 ← BigInst.WholeInst.dot s kept1
    let t6 ← BigInst.WholeInst.plus t4 t5
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        BigInst.WholeInst.zeroizeDefaultIsZeroesInst first
    let i4 := alloc.vec.Vec.len self.x
    let size ← core.num.Usize.div_ceil i4 b
    let s1 := alloc.vec.Vec.deref near
    let v ← check.fold_whole BigInst.WholeInst self.x s1 size
    let s2 := alloc.vec.Vec.deref near
    let v1 ← check.fold_whole BigInst.WholeInst self.y s2 size
    ok (true, { x := v, y := v1, z := t6 }, coins1)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Pile<T>}::delta]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Pile.delta
  {T : Type} (BigInst : check.Big T) (self : check.prove.Pile T)
  (x : store.Data) (shadow : Bool) (coins : mldsa.keccak.Stream) :
  Result (store.Data × mldsa.keccak.Stream)
  := do
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let out ← BigInst.WholeInst.minus t self.z
  let b ← alloc.vec.Vec.is_empty Global self.x
  let (coins1, out1) ←
    if b
    then ok (coins, out)
    else
      do
      let s ← BigInst.WholeInst.of x
      let x1 ← Slice.index_usize s 0#usize
      let (coins2, theta) ←
        BigInst.WholeInst.draw_many coins 1#usize (alloc.vec.Vec.new T)
      let left ←
        if shadow
        then
          do
          let t1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T)
              self.x 0#usize
          BigInst.WholeInst.minus t1 x1
        else
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
            self.x 0#usize
      let t1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) 
          self.y 0#usize
      let t2 ← BigInst.WholeInst.times x1 t1
      let t3 ← BigInst.WholeInst.plus out t2
      let t4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) theta
          0#usize
      let t5 ← BigInst.WholeInst.times t4 left
      let out2 ← BigInst.WholeInst.plus t3 t5
      ok (coins2, out2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ out1 ] : Array T 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let d ← BigInst.WholeInst.wrap ret
  ok (d, coins1)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Piles}::values]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Piles.values
  (self : check.prove.Piles) (ring : Std.Usize) (b : Std.Usize) :
  Result store.Data
  := do
  match ring.val with
  | 0 => check.prove.Pile.values k.K.Insts.Seed_engineCheckBig self.k b
  | 1 => check.prove.Pile.values fq.F.Insts.Seed_engineCheckBig self.f b
  | 2 => check.prove.Pile.values fp.P.Insts.Seed_engineCheckBig self.p b
  | 3 => check.prove.Pile.values lam.Lam.Insts.Seed_engineCheckBig self.a b
  | 4 => check.prove.Pile.values lam.Lam.Insts.Seed_engineCheckBig self.b b
  | _ => check.prove.Pile.values large.Six.Insts.Seed_engineCheckBig self.g b

/-- [seed_engine::check::prove::{seed_engine::check::prove::Piles}::fold]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Piles.fold
  (self : check.prove.Piles) (ring : Std.Usize) (kept : store.Data)
  (coins : mldsa.keccak.Stream) :
  Result (Bool × check.prove.Piles × mldsa.keccak.Stream)
  := do
  match ring.val with
  | 0 =>
    let (b, p, coins1) ←
      check.prove.Pile.fold k.K.Insts.Seed_engineCheckBig self.k kept coins
    ok (b, { self with k := p }, coins1)
  | 1 =>
    let (b, p, coins1) ←
      check.prove.Pile.fold fq.F.Insts.Seed_engineCheckBig self.f kept coins
    ok (b, { self with f := p }, coins1)
  | 2 =>
    let (b, p, coins1) ←
      check.prove.Pile.fold fp.P.Insts.Seed_engineCheckBig self.p kept coins
    ok (b, { self with p }, coins1)
  | 3 =>
    let (b, p, coins1) ←
      check.prove.Pile.fold lam.Lam.Insts.Seed_engineCheckBig self.a kept coins
    ok (b, { self with a := p }, coins1)
  | 4 =>
    let (b, p, coins1) ←
      check.prove.Pile.fold lam.Lam.Insts.Seed_engineCheckBig self.b kept coins
    ok (b, { self with b := p }, coins1)
  | _ =>
    let (b, p, coins1) ←
      check.prove.Pile.fold large.Six.Insts.Seed_engineCheckBig self.g kept
        coins
    ok (b, { self with g := p }, coins1)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Piles}::left]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Piles.left
  (self : check.prove.Piles) (ring : Std.Usize) : Result store.Data := do
  match ring.val with
  | 0 =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) 
        self.k.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k1 ] : Array k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.K ret)
  | 1 =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) 
        self.f.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array fq.F 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.F ret)
  | 2 =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.P) 
        self.p.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ p ] : Array fp.P 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.P ret)
  | 3 =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        self.a.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ l ] : Array lam.Lam
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.L ret)
  | 4 =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam)
        self.b.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ l ] : Array lam.Lam
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.L ret)
  | _ =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice large.Six)
        self.g.x 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ s ] : Array large.Six
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (store.Data.Large ret)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Piles}::delta]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Piles.delta
  (self : check.prove.Piles) (ring : Std.Usize) (x : store.Data)
  (shadow : Bool) (coins : mldsa.keccak.Stream) :
  Result (store.Data × mldsa.keccak.Stream)
  := do
  match ring.val with
  | 0 =>
    check.prove.Pile.delta k.K.Insts.Seed_engineCheckBig self.k x shadow coins
  | 1 =>
    check.prove.Pile.delta fq.F.Insts.Seed_engineCheckBig self.f x shadow coins
  | 2 =>
    check.prove.Pile.delta fp.P.Insts.Seed_engineCheckBig self.p x shadow coins
  | 3 =>
    check.prove.Pile.delta lam.Lam.Insts.Seed_engineCheckBig self.a x shadow
      coins
  | 4 =>
    check.prove.Pile.delta lam.Lam.Insts.Seed_engineCheckBig self.b x shadow
      coins
  | _ =>
    check.prove.Pile.delta large.Six.Insts.Seed_engineCheckBig self.g x shadow
      coins

/-- [seed_engine::check::prove::{impl core::clone::Clone for seed_engine::check::prove::Told<'a>}::clone]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Told.Insts.CoreCloneClone.clone
  (self : check.prove.Told) : Result check.prove.Told := do
  ok self

/-- Trait implementation: [seed_engine::check::prove::{impl core::clone::Clone for seed_engine::check::prove::Told<'a>}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Told.Insts.CoreCloneClone : core.clone.Clone check.prove.Told
  := {
  clone := check.prove.Told.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::check::prove::{impl core::marker::Copy for seed_engine::check::prove::Told<'a>}]
    Source: 'seed-engine/src/check/prove.rs' -/
@[reducible]
def _root_.seed_engine.check.prove.Told.Insts.CoreMarkerCopy : core.marker.Copy check.prove.Told
  := {
  cloneInst := check.prove.Told.Insts.CoreCloneClone
}

/-- [seed_engine::check::prove::senders]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.senders_loop.body
  {T : Type} (slotsWeighedInst : check.slots.Weighed T)
  (sides : Slice (check.Side T)) (plan : program.Plan) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (core.result.Result (alloc.vec.Vec T) Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok w))
  | some s =>
    let t ← slotsWeighedInst.weight plan.terms plan.parties.preparers j s
    let w1 ← alloc.vec.Vec.push w t
    let s1 ← Slice.index_usize sides s
    let b ← alloc.vec.Vec.is_empty Global s1.groups.entries
    if b
    then ok (cont (iter1, w1))
    else ok (done (core.result.Result.Err Abort.Order))

/-- [seed_engine::check::prove::senders]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.senders_loop
  {T : Type} (slotsWeighedInst : check.slots.Weighed T)
  (iter : core.ops.range.Range Std.Usize) (sides : Slice (check.Side T))
  (plan : program.Plan) (j : Std.Usize) (w : alloc.vec.Vec T) :
  Result (core.result.Result (alloc.vec.Vec T) Abort)
  := do
  loop
    (fun (iter1, w1) => check.prove.senders_loop.body slotsWeighedInst sides
      plan j iter1 w1)
    (iter, w)

/-- [seed_engine::check::prove::senders]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.senders
  {T : Type} (slotsWeighedInst : check.slots.Weighed T)
  (sides : Slice (check.Side T)) (plan : program.Plan) (j : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec T) Abort)
  := do
  let i := Slice.len sides
  check.prove.senders_loop slotsWeighedInst { start := 0#usize, «end» := i }
    sides plan j (alloc.vec.Vec.new T)

/-- [seed_engine::check::prove::at_node]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.at_node_loop.body
  {T : Type} (x : Slice T) (m : Std.Usize) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (u : alloc.vec.Vec T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec T))
    (alloc.vec.Vec T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let i1 ← m * size
    let i2 ← i1 + i
    let i3 := Slice.len x
    if i2 < i3
    then
      let i4 ← m * size
      let i5 ← i4 + i
      let t ← Slice.index_usize x i5
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) u i
      let u1 := index_mut_back t
      ok (cont (iter1, u1))
    else ok (cont (iter1, u))

/-- [seed_engine::check::prove::at_node]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.at_node_loop
  {T : Type} (iter : core.ops.range.Range Std.Usize) (x : Slice T)
  (m : Std.Usize) (size : Std.Usize) (u : alloc.vec.Vec T) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (iter1, u1) => check.prove.at_node_loop.body x m size iter1 u1)
    (iter, u)

/-- [seed_engine::check::prove::at_node]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.at_node
  {T : Type} (BigInst : check.Big T) (x : Slice T) (b : Std.Usize)
  (m : Std.Usize) («at» : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let i := Slice.len x
  let size ← core.num.Usize.div_ceil i b
  let t ←
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
  let i1 ← b * size
  let u ←
    alloc.vec.from_elem BigInst.WholeInst.coremarkerCopyInst.cloneInst t i1
  let u1 ←
    if (m >= b) && (size > 0#usize)
    then
      do
      let i2 := Slice.len x
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          T) u { «end» := i2 }
      let s1 ←
        core.slice.Slice.copy_from_slice BigInst.WholeInst.coremarkerCopyInst s
          x
      let u2 := index_mut_back s1
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut u2)
      let s3 ← BigInst.WholeInst.mix s2 «at» size size
      ok (deref_mut_back s3)
    else ok u
  let i2 ← if m < b
           then ok size
           else ok 0#usize
  check.prove.at_node_loop { start := 0#usize, «end» := i2 } x m size u1

/-- [seed_engine::check::prove::node]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.node_loop.body
  {T : Type} (BigInst : check.Big T) (w : T) (u : alloc.vec.Vec T)
  (v : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T))
    (check.prove.Rows T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) u i
    let t1 ← BigInst.WholeInst.times w t
    let t2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
    let (_, rows1) ←
      check.prove.Rows.product BigInst.WholeInst.zeroizeDefaultIsZeroesInst
        rows t1 t2
    ok (cont (iter1, rows1))

/-- [seed_engine::check::prove::node]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.node_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (w : T) (u : alloc.vec.Vec T)
  (v : alloc.vec.Vec T) :
  Result (check.prove.Rows T)
  := do
  loop
    (fun (iter1, rows1) => check.prove.node_loop.body BigInst w u v iter1
      rows1)
    (iter, rows)

/-- [seed_engine::check::prove::node]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.node
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (side : check.Side T) (w : T) (p : (Std.Usize × Std.Usize)) («at» : Slice T)
  :
  Result (check.prove.Rows T)
  := do
  let (b, m) := p
  let s := alloc.vec.Vec.deref side.x
  let u ← check.prove.at_node BigInst s b m «at»
  let s1 := alloc.vec.Vec.deref side.y
  let v ← check.prove.at_node BigInst s1 b m «at»
  let i := alloc.vec.Vec.len side.x
  let i1 ← core.num.Usize.div_ceil i b
  let rows1 ←
    check.prove.node_loop BigInst { start := 0#usize, «end» := i1 } rows w u v
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) u
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst) v
  ok rows1

/-- [seed_engine::check::prove::level]: loop body 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.level_loop0_loop0.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (w : Slice T) (b : Std.Usize) (m : Std.Usize) («at» : alloc.vec.Vec T)
  (iter : core.ops.range.Range Std.Usize) (rows : check.prove.Rows T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T))
    (check.prove.Rows T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some s =>
    let s1 ← Slice.index_usize sides s
    let t ← Slice.index_usize w s
    let s2 := alloc.vec.Vec.deref «at»
    let rows1 ← check.prove.node BigInst rows s1 t (b, m) s2
    ok (cont (iter1, rows1))

/-- [seed_engine::check::prove::level]: loop 1:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.level_loop0_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (sides : Slice (check.Side T)) (w : Slice T)
  (b : Std.Usize) (m : Std.Usize) («at» : alloc.vec.Vec T) :
  Result (check.prove.Rows T)
  := do
  loop
    (fun (iter1, rows1) => check.prove.level_loop0_loop0.body BigInst sides w b
      m «at» iter1 rows1)
    (iter, rows)

/-- [seed_engine::check::prove::level]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.level_loop0.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (w : Slice T) (b : Std.Usize) (rest : Slice T) (mask : Slice T)
  (iter : core.ops.range.Range Std.Usize) (rows : check.prove.Rows T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T))
    (check.prove.Rows T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some m =>
    let t ← BigInst.WholeInst.node m
    let «at» ← BigInst.WholeInst.basis b t
    let i := Slice.len sides
    let rows1 ←
      check.prove.level_loop0_loop0 BigInst { start := 0#usize, «end» := i }
        rows sides w b m «at»
    let i1 ← m - 1#usize
    let t1 ← Slice.index_usize rest i1
    let t2 ← Slice.index_usize w 0#usize
    let i2 ← m - 1#usize
    let t3 ← Slice.index_usize mask i2
    let t4 ← BigInst.WholeInst.times t2 t3
    let t5 ← BigInst.WholeInst.minus t1 t4
    let (_, rows2) ←
      check.prove.Rows.row BigInst.WholeInst.zeroizeDefaultIsZeroesInst rows1
        t5
    ok (cont (iter1, rows2))

/-- [seed_engine::check::prove::level]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.level_loop0
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (sides : Slice (check.Side T)) (w : Slice T)
  (b : Std.Usize) (rest : Slice T) (mask : Slice T) :
  Result (check.prove.Rows T)
  := do
  loop
    (fun (iter1, rows1) => check.prove.level_loop0.body BigInst sides w b rest
      mask iter1 rows1)
    (iter, rows)

/-- [seed_engine::check::prove::level]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.level
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (sides : Slice (check.Side T)) (w : Slice T) (b : Std.Usize) (rest : Slice T)
  (mask : Slice T) :
  Result (check.prove.Rows T)
  := do
  let i ← 2#usize * b
  let i1 ← i - 1#usize
  check.prove.level_loop0 BigInst { start := 1#usize, «end» := i1 } rows sides
    w b rest mask

/-- [seed_engine::check::prove::levels]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.levels_loop.body
  {T : Type} (BigInst : check.Big T) (w : Slice T) (p : program.Plan)
  (s : store.Store) (r : program.Ring) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec program.Place)
  (i1 : Std.Usize) (s1 : Slice (Array Std.U8 64#usize)) (s2 : Slice store.Data)
  (iter : core.ops.range.Range Std.Usize) (rows : check.prove.Rows T)
  (sides : Slice (check.Side T)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T)
    × (Slice (check.Side T))) ((core.result.Result Unit Abort) ×
    (check.prove.Rows T) × (Slice (check.Side T))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), rows, sides))
  | some l =>
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Place)
        v1 l
    let step ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice program.Step)
        p.steps p1
    match step.mask with
    | none => ok (done (core.result.Result.Err Abort.Order, rows, sides))
    | some mask =>
      match step.out with
      | none => ok (done (core.result.Result.Err Abort.Order, rows, sides))
      | some kept =>
        let i2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v l
        let d ← Slice.index_usize s2 l
        let s3 ← BigInst.WholeInst.of d
        let d1 ← store.Store.point s mask
        let s4 ← BigInst.WholeInst.of d1
        let rows1 ← check.prove.level BigInst rows sides w i2 s3 s4
        let i3 ← i + 1#usize
        let i4 ← i3 + l
        let view ← Slice.index_usize s1 i4
        let s5 ← firm.tally.coins view i1 r
        let (_, coin) ←
          BigInst.WholeInst.draw_many s5 1#usize (alloc.vec.Vec.new T)
        let d2 ← store.Store.point s kept
        let s6 ← BigInst.WholeInst.of d2
        let t ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) coin
            0#usize
        let (b, sides1) ← check.slots.fold BigInst sides p s false s6 t
        if b
        then ok (cont (iter1, rows1, sides1))
        else ok (done (core.result.Result.Err Abort.Test, rows1, sides1))

/-- [seed_engine::check::prove::levels]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.levels_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (sides : Slice (check.Side T)) (w : Slice T)
  (p : program.Plan) (s : store.Store) (r : program.Ring) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (v1 : alloc.vec.Vec program.Place)
  (i1 : Std.Usize) (s1 : Slice (Array Std.U8 64#usize)) (s2 : Slice store.Data)
  :
  Result ((core.result.Result Unit Abort) × (check.prove.Rows T) × (Slice
    (check.Side T)))
  := do
  loop
    (fun (iter1, rows1, sides1) => check.prove.levels_loop.body BigInst w p s r
      i v v1 i1 s1 s2 iter1 rows1 sides1)
    (iter, rows, sides)

/-- [seed_engine::check::prove::levels]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.levels
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (sides : Slice (check.Side T)) (w : Slice T) (t : check.prove.Told) :
  Result ((core.result.Result Unit Abort) × (check.prove.Rows T) × (Slice
    (check.Side T)))
  := do
  let i := alloc.vec.Vec.len t.test.levels
  check.prove.levels_loop BigInst { start := 0#usize, «end» := i } rows sides w
    t.plan t.store t.test.ring t.test.weighed t.test.blocks t.test.levels
    t.check t.views t.rest

/-- [seed_engine::check::prove::form]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.form_loop.body
  {T : Type} (BigInst : check.Big T) (v : alloc.vec.Vec T)
  (v1 : alloc.vec.Vec T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T))
    (check.prove.Rows T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i
    let t1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v1 i
    let (_, rows1) ←
      check.prove.Rows.product BigInst.WholeInst.zeroizeDefaultIsZeroesInst
        rows t t1
    ok (cont (iter1, rows1))

/-- [seed_engine::check::prove::form]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.form_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (v : alloc.vec.Vec T) (v1 : alloc.vec.Vec T) :
  Result (check.prove.Rows T)
  := do
  loop
    (fun (iter1, rows1) => check.prove.form_loop.body BigInst v v1 iter1 rows1)
    (iter, rows)

/-- [seed_engine::check::prove::form]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.form
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (side : check.Side T) (lin : T) :
  Result (Std.Usize × (check.prove.Rows T))
  := do
  let i := alloc.vec.Vec.len side.x
  let rows1 ←
    check.prove.form_loop BigInst { start := 0#usize, «end» := i } rows 
      side.x side.y
  check.prove.Rows.row BigInst.WholeInst.zeroizeDefaultIsZeroesInst rows1 lin

/-- [seed_engine::check::prove::forms]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.forms_loop.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (wanted : Bool) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (parts : alloc.vec.Vec T)
  (inner : alloc.vec.Vec (Option Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T)
    × (alloc.vec.Vec T) × (alloc.vec.Vec (Option Std.Usize)))
    ((check.prove.Rows T) × (alloc.vec.Vec T) × (alloc.vec.Vec (Option
    Std.Usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, parts, inner))
  | some s =>
    let t ←
      BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default
    let s1 ← Slice.index_usize sides s
    let t1 ← BigInst.WholeInst.minus t s1.z
    let parts1 ← alloc.vec.Vec.push parts t1
    let s2 ← Slice.index_usize sides s
    let b ← alloc.vec.Vec.is_empty Global s2.x
    if wanted && (¬ b)
    then
      let s3 ← Slice.index_usize sides s
      let t2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) parts1 s
      let (i, rows1) ← check.prove.form BigInst rows s3 t2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          Std.Usize)) inner s
      let inner1 := index_mut_back (some i)
      ok (cont (iter1, rows1, parts1, inner1))
    else ok (cont (iter1, rows, parts1, inner))

/-- [seed_engine::check::prove::forms]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.forms_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (sides : Slice (check.Side T)) (wanted : Bool)
  (parts : alloc.vec.Vec T) (inner : alloc.vec.Vec (Option Std.Usize)) :
  Result ((check.prove.Rows T) × (alloc.vec.Vec T) × (alloc.vec.Vec (Option
    Std.Usize)))
  := do
  loop
    (fun (iter1, rows1, parts1, inner1) => check.prove.forms_loop.body BigInst
      sides wanted iter1 rows1 parts1 inner1)
    (iter, rows, parts, inner)

/-- [seed_engine::check::prove::forms]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.forms
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (sides : Slice (check.Side T)) (wanted : Bool) :
  Result (((alloc.vec.Vec T) × (alloc.vec.Vec (Option Std.Usize))) ×
    (check.prove.Rows T))
  := do
  let i := Slice.len sides
  let parts := alloc.vec.Vec.with_capacity T i
  let i1 := Slice.len sides
  let inner ←
    alloc.vec.from_elem (core.option.Option.Insts.CoreCloneClone
      core.clone.CloneUsize) none i1
  let i2 := Slice.len sides
  let (rows1, parts1, inner1) ←
    check.prove.forms_loop BigInst { start := 0#usize, «end» := i2 } rows sides
      wanted parts inner
  ok ((parts1, inner1), rows1)

/-- [seed_engine::check::prove::opens]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.opens_loop.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (w : Slice T) (v : alloc.vec.Vec program.firm.Last) (s : Slice store.Data)
  (rest : Slice store.Data) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (parts : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T)
    × (Slice T)) ((check.prove.Rows T) × (Slice T)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rows, parts))
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let t ← Slice.index_usize w l.slot
    let s1 ← Slice.index_usize sides l.slot
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s1.x
        0#usize
    let t2 ← BigInst.WholeInst.times t t1
    let d ← Slice.index_usize rest i
    let s2 ← BigInst.WholeInst.of d
    let t3 ← Slice.index_usize s2 0#usize
    let t4 ← BigInst.WholeInst.plus t2 t3
    let (_, rows1) ←
      check.prove.Rows.row BigInst.WholeInst.zeroizeDefaultIsZeroesInst rows t4
    let t5 ← Slice.index_usize parts l.slot
    let d1 ← Slice.index_usize s i
    let s3 ← BigInst.WholeInst.of d1
    let t6 ← Slice.index_usize s3 0#usize
    let s4 ← Slice.index_usize sides l.slot
    let t7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s4.y
        0#usize
    let t8 ← BigInst.WholeInst.times t6 t7
    let t9 ← BigInst.WholeInst.plus t5 t8
    let s5 ← Slice.update parts l.slot t9
    ok (cont (iter1, rows1, s5))

/-- [seed_engine::check::prove::opens]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.opens_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (sides : Slice (check.Side T)) (w : Slice T)
  (v : alloc.vec.Vec program.firm.Last) (s : Slice store.Data)
  (parts : Slice T) (rest : Slice store.Data) :
  Result ((check.prove.Rows T) × (Slice T))
  := do
  loop
    (fun (iter1, rows1, parts1) => check.prove.opens_loop.body BigInst sides w
      v s rest iter1 rows1 parts1)
    (iter, rows, parts)

/-- [seed_engine::check::prove::opens]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.opens
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (sides : Slice (check.Side T)) (w : Slice T) (t : check.prove.Told)
  (parts : Slice T) :
  Result ((check.prove.Rows T) × (Slice T))
  := do
  let i := alloc.vec.Vec.len t.test.levels
  let rest ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice store.Data) t.rest
      { start := i }
  let i1 := alloc.vec.Vec.len t.test.lasts
  check.prove.opens_loop BigInst { start := 0#usize, «end» := i1 } rows sides w
    t.test.lasts t.opened parts rest

/-- [seed_engine::check::prove::shown]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.shown
  {T : Type} (BigInst : check.Big T) (shadow : Bool) (opened : store.Data) :
  Result T
  := do
  if shadow
  then let s ← BigInst.WholeInst.of opened
       Slice.index_usize s 0#usize
  else
    BigInst.WholeInst.zeroizeDefaultIsZeroesInst.coredefaultDefaultInst.default

/-- [seed_engine::check::prove::on_lasts]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.on_lasts_loop.body
  {T : Type} (BigInst : check.Big T) (sides : Slice (check.Side T))
  (w : Slice T) (s : store.Store) (v : alloc.vec.Vec program.firm.Last)
  (s1 : Slice store.Data) (b : Bool) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T))
    (check.prove.Rows T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let d ← Slice.index_usize s1 i
    let x ← check.prove.shown BigInst b d
    let t ← Slice.index_usize w l.slot
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        program.firm.Last) v i
    let d1 ← store.Store.point s l1.blind
    let s2 ← BigInst.WholeInst.of d1
    let t1 ← Slice.index_usize s2 0#usize
    let t2 ← BigInst.WholeInst.times t t1
    let s3 ← Slice.index_usize sides l.slot
    let t3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s3.x
        0#usize
    let t4 ← BigInst.WholeInst.minus t3 x
    let (_, rows1) ←
      check.prove.Rows.product BigInst.WholeInst.zeroizeDefaultIsZeroesInst
        rows t2 t4
    ok (cont (iter1, rows1))

/-- [seed_engine::check::prove::on_lasts]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.on_lasts_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (sides : Slice (check.Side T)) (w : Slice T)
  (s : store.Store) (v : alloc.vec.Vec program.firm.Last)
  (s1 : Slice store.Data) (b : Bool) :
  Result (check.prove.Rows T)
  := do
  loop
    (fun (iter1, rows1) => check.prove.on_lasts_loop.body BigInst sides w s v
      s1 b iter1 rows1)
    (iter, rows)

/-- [seed_engine::check::prove::on_lasts]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.on_lasts
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (sides : Slice (check.Side T)) (w : Slice T) (t : check.prove.Told) :
  Result (check.prove.Rows T)
  := do
  let i := alloc.vec.Vec.len t.test.lasts
  check.prove.on_lasts_loop BigInst { start := 0#usize, «end» := i } rows sides
    w t.store t.test.lasts t.opened t.shadow

/-- [seed_engine::check::prove::input]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.input
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T)
  (row : Option Std.Usize) (product : Std.Usize) :
  Result (check.prove.Rows T)
  := do
  match row with
  | none => ok rows
  | some row1 =>
    check.prove.Rows.input BigInst.WholeInst.zeroizeDefaultIsZeroesInst rows
      row1 product

/-- [seed_engine::check::prove::on_parts]: loop body 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop_body]
def _root_.seed_engine.check.prove.on_parts_loop.body
  {T : Type} (BigInst : check.Big T) (w : Slice T) (s : store.Store)
  (v : alloc.vec.Vec (Option program.Wire)) (parts : Slice T)
  (inner : Slice (Option Std.Usize)) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (check.prove.Rows T))
    (check.prove.Rows T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some s1 =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        program.Wire)) v s1
    match o1 with
    | none => ok (cont (iter1, rows))
    | some blind =>
      let t ← Slice.index_usize w s1
      let d ← store.Store.point s blind
      let s2 ← BigInst.WholeInst.of d
      let t1 ← Slice.index_usize s2 0#usize
      let t2 ← BigInst.WholeInst.times t t1
      let t3 ← Slice.index_usize parts s1
      let («at», rows1) ←
        check.prove.Rows.product BigInst.WholeInst.zeroizeDefaultIsZeroesInst
          rows t2 t3
      let o2 ← Slice.index_usize inner s1
      let rows2 ← check.prove.input BigInst rows1 o2 «at»
      ok (cont (iter1, rows2))

/-- [seed_engine::check::prove::on_parts]: loop 0:
    Source: 'seed-engine/src/check/prove.rs' -/
@[rust_loop]
def _root_.seed_engine.check.prove.on_parts_loop
  {T : Type} (BigInst : check.Big T) (iter : core.ops.range.Range Std.Usize)
  (rows : check.prove.Rows T) (w : Slice T) (s : store.Store)
  (v : alloc.vec.Vec (Option program.Wire)) (parts : Slice T)
  (inner : Slice (Option Std.Usize)) :
  Result (check.prove.Rows T)
  := do
  loop
    (fun (iter1, rows1) => check.prove.on_parts_loop.body BigInst w s v parts
      inner iter1 rows1)
    (iter, rows)

/-- [seed_engine::check::prove::on_parts]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.on_parts
  {T : Type} (BigInst : check.Big T) (rows : check.prove.Rows T) (w : Slice T)
  (t : check.prove.Told) (parts : Slice T) (inner : Slice (Option Std.Usize)) :
  Result (check.prove.Rows T)
  := do
  let i := alloc.vec.Vec.len t.test.rows
  check.prove.on_parts_loop BigInst { start := 0#usize, «end» := i } rows w
    t.store t.test.rows parts inner

/-- [seed_engine::check::prove::told]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.told
  {T : Type} (slotsWeighedInst : check.slots.Weighed T)
  (rows : check.prove.Rows T) (t : check.prove.Told) :
  Result ((core.result.Result Unit Abort) × (check.prove.Rows T))
  := do
  let a ← Slice.index_usize t.views t.test.weighed
  let coins ← firm.tally.coins a t.check t.test.ring
  let (sides, _) ←
    check.slots.split slotsWeighedInst.BigInst t.plan t.test t.store coins
      t.without true
  let s := alloc.vec.Vec.deref sides
  let r ← check.prove.senders slotsWeighedInst s t.plan t.j
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sides)
    let s2 := alloc.vec.Vec.deref val
    let (r1, rows1, s3) ←
      check.prove.levels slotsWeighedInst.BigInst rows s1 s2 t
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i ← firm.rule.TALLY_ROWS
      let b ← rule.off t.without i
      let sides1 := deref_mut_back s3
      let s4 := alloc.vec.Vec.deref sides1
      let b1 ← alloc.vec.Vec.is_empty Global t.test.lasts
      let ((parts, inner), rows2) ←
        check.prove.forms slotsWeighedInst.BigInst rows1 s4 ((¬ b) && b1)
      let s5 := alloc.vec.Vec.deref sides1
      let s6 := alloc.vec.Vec.deref val
      let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut parts)
      let (rows3, s8) ←
        check.prove.opens slotsWeighedInst.BigInst rows2 s5 s6 t s7
      let (rows4, parts1) ←
        if ¬ b
        then
          do
          let s9 := alloc.vec.Vec.deref sides1
          let s10 := alloc.vec.Vec.deref val
          let rows5 ←
            check.prove.on_lasts slotsWeighedInst.BigInst rows3 s9 s10 t
          let s11 := alloc.vec.Vec.deref val
          let parts2 := deref_mut_back1 s8
          let s12 := alloc.vec.Vec.deref parts2
          let s13 := alloc.vec.Vec.deref inner
          let rows6 ←
            check.prove.on_parts slotsWeighedInst.BigInst rows5 s11 t s12 s13
          let i1 := alloc.vec.Vec.len t.test.levels
          let i2 := alloc.vec.Vec.len t.test.lasts
          let i3 ← i1 + i2
          let d ← Slice.index_usize t.rest i3
          let s14 ← slotsWeighedInst.BigInst.WholeInst.of d
          let t1 ← Slice.index_usize s14 0#usize
          let (_, rows7) ←
            check.prove.Rows.row
              slotsWeighedInst.BigInst.WholeInst.zeroizeDefaultIsZeroesInst
              rows6 t1
          ok (rows7, parts2)
        else let parts2 := deref_mut_back1 s8
             ok (rows3, parts2)
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          slotsWeighedInst.BigInst.WholeInst.zeroizeDefaultIsZeroesInst) parts1
      ok (core.result.Result.Ok (), rows4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (r2, rows1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, rows)

/-- [seed_engine::check::prove::{seed_engine::check::prove::Book}::told]:
    Source: 'seed-engine/src/check/prove.rs' -/
def _root_.seed_engine.check.prove.Book.told
  (self : check.prove.Book) (t : check.prove.Told) :
  Result ((core.result.Result Unit Abort) × check.prove.Book)
  := do
  match t.test.ring with
  | program.Ring.Bit => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Residue => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.K =>
    let (r, r1) ←
      check.prove.told k.K.Insts.Seed_engineCheckSlotsWeighed self.k t
    ok (r, { self with k := r1 })
  | program.Ring.F =>
    let (r, r1) ←
      check.prove.told fq.F.Insts.Seed_engineCheckSlotsWeighed self.f t
    ok (r, { self with f := r1 })
  | program.Ring.Z _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.L i =>
    match i.val with
    | 17 =>
      let (r, r1) ←
        check.prove.told lam.Lam.Insts.Seed_engineCheckSlotsWeighed self.a t
      ok (r, { self with a := r1 })
    | _ => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.P => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Six => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Short => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.P26 =>
    let (r, r1) ←
      check.prove.told fp.P.Insts.Seed_engineCheckSlotsWeighed self.p t
    ok (r, { self with p := r1 })
  | program.Ring.Large => ok (core.result.Result.Err Abort.Order, self)
  | program.Ring.Large6 => ok (core.result.Result.Err Abort.Order, self)

end seed_engine
