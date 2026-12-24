-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.CoreSrcArrayEquality
import Rust.NunatakCores.Funs.CoreSrcOption
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::batches]: loop body 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.batches_loop0_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        items.Name)) v1 i
    match o1 with
    | none => ok (cont (iter1, out))
    | some «name» =>
      let s := alloc.vec.Vec.deref out
      let b ←
        core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
          core.cmp.PartialEqU8) s «name».batch
      if b
      then ok (cont (iter1, out))
      else
        let out1 ← alloc.vec.Vec.push out «name».batch
        ok (cont (iter1, out1))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::batches]: loop 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.batches_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => items.Order.batches_loop0_loop0.body v k iter1 out1)
    (iter, out)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::batches]: loop body 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.batches_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let i := alloc.vec.Vec.len v1
    let out1 ←
      items.Order.batches_loop0_loop0 { start := 0#usize, «end» := i } v out k
    ok (cont (iter1, out1))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::batches]: loop 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.batches_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => items.Order.batches_loop0.body v iter1 out1)
    (iter, out)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::batches]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Order.batches
  (self : items.Order) : Result (alloc.vec.Vec (Array Std.U8 64#usize)) := do
  let i := alloc.vec.Vec.len self.attempts
  items.Order.batches_loop0 { start := 0#usize, «end» := i } self.attempts
    (alloc.vec.Vec.new (Array Std.U8 64#usize))

/-- [nunatak_cores::items::held]: loop body 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.held_loop0.body
  (rids : Slice (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ← Slice.index_usize rids b
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_cores::items::held]: loop 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.held_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rids : Slice (Array Std.U8 64#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.held_loop0.body rids iter1 out1)
    (iter, out)

/-- [nunatak_cores::items::held]: loop body 2:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.held_loop1_loop0.body
  (g : Slice (alloc.vec.Vec Std.U8)) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values1)
  | some i =>
    let v ← Slice.index_usize g y
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i
    let i2 ← lift (UScalar.cast .U32 i1)
    let values2 ← alloc.vec.Vec.push values1 i2
    ok (cont (iter1, values2))

/-- [nunatak_cores::items::held]: loop 2:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.held_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice (alloc.vec.Vec Std.U8))
  (y : Std.Usize) (values1 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, values2) => items.held_loop1_loop0.body g y iter1 values2)
    (iter, values1)

/-- [nunatak_cores::items::held]: loop body 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.held_loop1.body
  (g : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let v ← Slice.index_usize g y
    let i := alloc.vec.Vec.len v
    let values1 := alloc.vec.Vec.with_capacity Std.U32 i
    let v1 ← Slice.index_usize g y
    let i1 := alloc.vec.Vec.len v1
    let values2 ←
      items.held_loop1_loop0 { start := 0#usize, «end» := i1 } g y values1
    let s := alloc.vec.Vec.deref values2
    let out1 ← seed_engine.wire.put_values out s 3#usize
    ok (cont (iter1, out1))

/-- [nunatak_cores::items::held]: loop 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.held_loop1
  (iter : core.ops.range.Range Std.Usize) (g : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.held_loop1.body g iter1 out1)
    (iter, out)

/-- [nunatak_cores::items::held]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.held
  (rids : Slice (Array Std.U8 64#usize)) (g : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len rids
  let out ←
    items.held_loop0 { start := 0#usize, «end» := i } rids (alloc.vec.Vec.new
      Std.U8)
  let i1 := Slice.len g
  items.held_loop1 { start := 0#usize, «end» := i1 } g out

/-- [nunatak_cores::items::{impl core::ops::drop::Drop for nunatak_cores::items::Attempt}::drop]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Attempt.Insts.CoreOpsDropDrop.drop
  (self : items.Attempt) : Result items.Attempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.w
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) self.zeta
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.bit_zeta
  let (f, k) := self.shown
  let f1 ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes f
  let k1 ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes k
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.joint
  ok
    {
      self
        with
        w := v,
        zeta := v1,
        bit_zeta := v2,
        shown := (f1, k1),
        mask := v3,
        joint := v4
    }

/-- [nunatak_cores::items::{impl core::ops::drop::Drop for nunatak_cores::items::Item}::drop]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Item.Insts.CoreOpsDropDrop.drop
  (self : items.Item) : Result items.Item := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.points
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.bits
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  ok { self with points := v, bits := v1, own := v2 }

/-- [nunatak_cores::items::{impl core::clone::Clone for nunatak_cores::items::Name}::clone]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Name.Insts.CoreCloneClone.clone
  (self : items.Name) : Result items.Name := do
  ok self

/-- Trait implementation: [nunatak_cores::items::{impl core::clone::Clone for nunatak_cores::items::Name}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Name.Insts.CoreCloneClone : core.clone.Clone items.Name := {
  clone := items.Name.Insts.CoreCloneClone.clone
}

/-- [nunatak_cores::items::{impl core::cmp::PartialEq<nunatak_cores::items::Name> for nunatak_cores::items::Name}::eq]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Name.Insts.CoreCmpPartialEqName.eq
  (self : items.Name) (other : items.Name) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.batch
      other.batch
  if b
  then ok (self.index = other.index)
  else ok false

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop body 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.encode_loop0.body
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) batches b
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.Order.encode_loop0.body batches iter1 out1)
    (iter, out)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop body 3:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.encode_loop1_loop0_loop0.body
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) («name» : items.Name)
  (iter : core.ops.range.Range Std.Usize) (entry : Array Std.U8 3#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    3#usize)) (Array Std.U8 3#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some b =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) batches b
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a «name».batch
    if b1
    then
      let i ← lift (UScalar.cast .U8 b)
      let i1 ← i + 1#u8
      let i2 ← lift (UScalar.cast .U8 «name».index)
      let i3 ← «name».index >>> 8#i32
      let i4 ← lift (UScalar.cast .U8 i3)
      ok (cont (iter1, Array.make 3#usize [ i1, i2, i4 ]))
    else ok (cont (iter1, entry))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop 3:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.encode_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (entry : Array Std.U8 3#usize) («name» : items.Name) :
  Result (Array Std.U8 3#usize)
  := do
  loop
    (fun (iter1, entry1) => items.Order.encode_loop1_loop0_loop0.body batches
      «name» iter1 entry1)
    (iter, entry)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop body 2:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.encode_loop1_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let entry := Array.repeat 3#usize 0#u8
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        items.Name)) v1 i
    match o1 with
    | none =>
      let s ← lift (Array.to_slice entry)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    | some «name» =>
      let i1 := alloc.vec.Vec.len batches
      let entry1 ←
        items.Order.encode_loop1_loop0_loop0 { start := 0#usize, «end» := i1 }
          batches entry «name»
      let s ← lift (Array.to_slice entry1)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop 2:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.encode_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.Order.encode_loop1_loop0.body v batches k iter1
      out1)
    (iter, out)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop body 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.encode_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) v k
    let i := alloc.vec.Vec.len v1
    let out1 ←
      items.Order.encode_loop1_loop0 { start := 0#usize, «end» := i } v batches
        out k
    ok (cont (iter1, out1))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]: loop 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.encode_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => items.Order.encode_loop1.body v batches iter1 out1)
    (iter, out)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::encode]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Order.encode
  (self : items.Order) : Result (alloc.vec.Vec Std.U8) := do
  let batches ← items.Order.batches self
  let a ← lift (core.num.U32.to_le_bytes self.signers)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := alloc.vec.Vec.len self.attempts
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 := alloc.vec.Vec.len batches
  let i3 ← lift (UScalar.cast .U8 i2)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i1, i3 ]))
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let i4 := alloc.vec.Vec.len batches
  let out2 ←
    items.Order.encode_loop0 { start := 0#usize, «end» := i4 } batches out1
  let i5 := alloc.vec.Vec.len self.attempts
  let out3 ←
    items.Order.encode_loop1 { start := 0#usize, «end» := i5 } self.attempts
      batches out2
  if self.approvers != 0#u32
  then
    let a1 ← lift (core.num.U32.to_le_bytes self.approvers)
    let s2 ← lift (Array.to_slice a1)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
  else ok out3

/-- Trait implementation: [nunatak_cores::items::{impl core::marker::Copy for nunatak_cores::items::Name}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Name.Insts.CoreMarkerCopy : core.marker.Copy items.Name := {
  cloneInst := items.Name.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_cores::items::{impl core::marker::StructuralPartialEq for nunatak_cores::items::Name}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Name.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Name := {
}

/-- Trait implementation: [nunatak_cores::items::{impl core::cmp::PartialEq<nunatak_cores::items::Name> for nunatak_cores::items::Name}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
impl_def items.Name.Insts.CoreCmpPartialEqName : core.cmp.PartialEq items.Name
  items.Name := {
  eq := items.Name.Insts.CoreCmpPartialEqName.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Name.Insts.CoreCmpPartialEqName
}

/-- [nunatak_cores::items::{impl core::cmp::Eq for nunatak_cores::items::Name}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Name.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Name) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::items::{impl core::cmp::Eq for nunatak_cores::items::Name}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Name.Insts.CoreCmpEq : core.cmp.Eq items.Name := {
  partialEqInst := items.Name.Insts.CoreCmpPartialEqName
  assert_fields_are_eq := items.Name.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak_cores::items::{impl core::ops::drop::Drop for nunatak_cores::items::Item}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Item.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Item := {
  drop := items.Item.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak_cores::items::{impl core::ops::drop::Drop for nunatak_cores::items::Attempt}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Attempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop items.Attempt := {
  drop := items.Attempt.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_cores::items::{impl core::clone::Clone for nunatak_cores::items::Order}::clone]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Order.Insts.CoreCloneClone.clone
  (self : items.Order) : Result items.Order := do
  let i ← lift (core.clone.impls.CloneU32.clone self.signers)
  let i1 ← lift (core.clone.impls.CloneU32.clone self.approvers)
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
      (core.option.Option.Insts.CoreCloneClone
      items.Name.Insts.CoreCloneClone)) self.attempts
  ok { signers := i, approvers := i1, attempts := v }

/-- Trait implementation: [nunatak_cores::items::{impl core::clone::Clone for nunatak_cores::items::Order}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Order.Insts.CoreCloneClone : core.clone.Clone items.Order := {
  clone := items.Order.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_cores::items::{impl core::marker::StructuralPartialEq for nunatak_cores::items::Order}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Order.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq items.Order := {
}

/-- [nunatak_cores::items::{impl core::cmp::PartialEq<nunatak_cores::items::Order> for nunatak_cores::items::Order}::eq]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Order.Insts.CoreCmpPartialEqOrder.eq
  (self : items.Order) (other : items.Order) : Result Bool := do
  if self.signers = other.signers
  then
    if self.approvers = other.approvers
    then
      alloc.vec.partial_eq.PartialEqVec.eq (core.cmp.PartialEqVec
        (core.option.Option.Insts.CoreCmpPartialEqOption
        items.Name.Insts.CoreCmpPartialEqName)) self.attempts other.attempts
    else ok false
  else ok false

/-- Trait implementation: [nunatak_cores::items::{impl core::cmp::PartialEq<nunatak_cores::items::Order> for nunatak_cores::items::Order}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
impl_def items.Order.Insts.CoreCmpPartialEqOrder : core.cmp.PartialEq
  items.Order items.Order := {
  eq := items.Order.Insts.CoreCmpPartialEqOrder.eq
  ne := core.cmp.PartialEq.ne.trait_default
    items.Order.Insts.CoreCmpPartialEqOrder
}

/-- [nunatak_cores::items::{impl core::cmp::Eq for nunatak_cores::items::Order}::assert_fields_are_eq]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Order.Insts.CoreCmpEq.assert_fields_are_eq
  (self : items.Order) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_cores::items::{impl core::cmp::Eq for nunatak_cores::items::Order}]
    Source: 'nunatak-cores/src/items.rs' -/
@[reducible]
def _root_.nunatak_cores.items.Order.Insts.CoreCmpEq : core.cmp.Eq items.Order := {
  partialEqInst := items.Order.Insts.CoreCmpPartialEqOrder
  assert_fields_are_eq := items.Order.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::decode]: loop body 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.decode_loop0_loop0.body
  (body : Slice Std.U8) (listed : Std.Usize) (parts : Std.Usize)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (named : alloc.vec.Vec items.Name) (good : Bool)
  (names : alloc.vec.Vec (Option items.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Name) × Bool × (alloc.vec.Vec (Option items.Name))) ((alloc.vec.Vec
    items.Name) × Bool × (alloc.vec.Vec (Option items.Name))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (named, good, names))
  | some i =>
    let i1 ← 64#usize * listed
    let i2 ← 6#usize + i1
    let i3 ← k * parts
    let i4 ← i3 + i
    let i5 ← 3#usize * i4
    let i6 ← i2 + i5
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
        { start := i6 }
    let entry ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s
        { «end» := 3#usize }
    let i7 ← Slice.index_usize entry 0#usize
    let b ← lift (UScalar.cast .Usize i7)
    let i8 ← Slice.index_usize entry 1#usize
    let i9 ← lift (UScalar.cast .Usize i8)
    let i10 ← Slice.index_usize entry 2#usize
    let i11 ← lift (UScalar.cast .Usize i10)
    let i12 ← 256#usize * i11
    let index ← i9 + i12
    let b1 : Bool ←
      if b <= listed
      then do
           let i13 ← profile.MOST_ATTEMPTS * parts
           ok (index < i13)
      else ok false
    if b = 0#usize
    then
      let names1 ← alloc.vec.Vec.push names none
      ok (cont (iter1, named, good && b1, names1))
    else
      if b > listed
      then
        let names1 ← alloc.vec.Vec.push names none
        ok (cont (iter1, named, good && b1, names1))
      else
        let a := Array.repeat 64#usize 0#u8
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut a)
        let i13 ← b - 1#usize
        let i14 ← 64#usize * i13
        let i15 ← 6#usize + i14
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) body
            { start := i15 }
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s2
            { «end» := 64#usize }
        let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s1 s3
        let s5 := alloc.vec.Vec.deref named
        let a1 := to_slice_mut_back s4
        let b2 ←
          core.slice.Slice.contains items.Name.Insts.CoreCmpPartialEqName s5
            { batch := a1, index }
        let named1 ←
          alloc.vec.Vec.push named ({ batch := a1, index } : items.Name)
        let names1 ←
          alloc.vec.Vec.push names (some ({ batch := a1, index } : items.Name))
        ok (cont (iter1, named1, (good && b1) && (¬ b2), names1))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::decode]: loop 1:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.decode_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  (listed : Std.Usize) (parts : Std.Usize) (named : alloc.vec.Vec items.Name)
  (good : Bool) (k : Std.Usize) (names : alloc.vec.Vec (Option items.Name)) :
  Result ((alloc.vec.Vec items.Name) × Bool × (alloc.vec.Vec (Option
    items.Name)))
  := do
  loop
    (fun (iter1, named1, good1, names1) => items.Order.decode_loop0_loop0.body
      body listed parts k iter1 named1 good1 names1)
    (iter, named, good, names)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::decode]: loop body 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.items.Order.decode_loop0.body
  (body : Slice Std.U8) (listed : Std.Usize) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (named : alloc.vec.Vec items.Name) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Option items.Name))) × (alloc.vec.Vec items.Name) × Bool)
    ((alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, good))
  | some k =>
    let (named1, good1, names) ←
      items.Order.decode_loop0_loop0 { start := 0#usize, «end» := parts } body
        listed parts named good k (alloc.vec.Vec.new (Option items.Name))
    let v1 ← alloc.vec.Vec.push v names
    ok (cont (iter1, v1, named1, good1))

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::decode]: loop 0:
    Source: 'nunatak-cores/src/items.rs' -/
@[rust_loop]
def _root_.nunatak_cores.items.Order.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U8)
  (listed : Std.Usize) (parts : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec (Option items.Name)))
  (named : alloc.vec.Vec items.Name) (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Option items.Name))) × Bool)
  := do
  loop
    (fun (iter1, v1, named1, good1) => items.Order.decode_loop0.body body
      listed parts iter1 v1 named1 good1)
    (iter, v, named, good)

/-- [nunatak_cores::items::{nunatak_cores::items::Order}::decode]:
    Source: 'nunatak-cores/src/items.rs' -/
def _root_.nunatak_cores.items.Order.decode
  (profile1 : profile.Profile) (body : Slice Std.U8) :
  Result (core.result.Result items.Order seed_engine.Abort)
  := do
  let i := Slice.len body
  if i < 6#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← Slice.index_usize body 4#usize
    let count ← lift (UScalar.cast .Usize i1)
    let i2 ← Slice.index_usize body 5#usize
    let listed ← lift (UScalar.cast .Usize i2)
    let parts ← 1#usize + profile1.stages
    let i3 ← 64#usize * listed
    let i4 ← 6#usize + i3
    let i5 ← 3#usize * count
    let i6 ← i5 * parts
    let «end» ← i4 + i6
    if count = 0#usize
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      if count > profile.MOST_ATTEMPTS
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let i7 := Slice.len body
        let i8 ←
          lift (UScalar.cast_fromBool .Usize (profile1.approvers > 0#usize))
        let i9 ← 4#usize * i8
        let i10 ← «end» + i9
        if i7 != i10
        then ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else
          let i11 ← Slice.index_usize body 0#usize
          let i12 ← Slice.index_usize body 1#usize
          let i13 ← Slice.index_usize body 2#usize
          let i14 ← Slice.index_usize body 3#usize
          let signers ←
            lift (core.num.U32.from_le_bytes
              (Array.make 4#usize [ i11, i12, i13, i14 ]))
          let approvers ←
            if profile1.approvers > 0#usize
            then
              do
              let i15 ← Slice.index_usize body «end»
              let i16 ← «end» + 1#usize
              let i17 ← Slice.index_usize body i16
              let i18 ← «end» + 2#usize
              let i19 ← Slice.index_usize body i18
              let i20 ← «end» + 3#usize
              let i21 ← Slice.index_usize body i20
              ok (core.num.U32.from_le_bytes
                (Array.make 4#usize [ i15, i17, i19, i21 ]))
            else ok 0#u32
          let b ← profile.Profile.admits profile1 signers approvers
          if b
          then
            let (v, good) ←
              items.Order.decode_loop0 { start := 0#usize, «end» := count }
                body listed parts (alloc.vec.Vec.new (alloc.vec.Vec (Option
                items.Name))) (alloc.vec.Vec.new items.Name) true
            if good
            then
              let v1 ← items.Order.encode { signers, approvers, attempts := v }
              let b1 ←
                alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
                  core.cmp.PartialEqU8 v1 body
              if b1
              then
                ok (core.result.Result.Ok
                  { signers, approvers, attempts := v })
              else ok (core.result.Result.Err seed_engine.Abort.Malformed)
            else ok (core.result.Result.Err seed_engine.Abort.Malformed)
          else ok (core.result.Result.Err seed_engine.Abort.Order)

end nunatak_cores
