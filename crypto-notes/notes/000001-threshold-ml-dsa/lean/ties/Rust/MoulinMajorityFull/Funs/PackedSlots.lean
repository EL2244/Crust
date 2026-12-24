-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.PackedShape
import Rust.MoulinMajorityFull.Funs.Shamir
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedShape
import Rust.MoulinMajorityFull.Types.PackedSlots
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::new]: loop body 0:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.slots.SlotReader.new_loop.body
  {F : Type} (fieldScalarInst : field.Scalar F) (parties : alloc.vec.Vec F)
  (slots : alloc.vec.Vec F) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec F))) (alloc.vec.Vec (alloc.vec.Vec F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some s =>
    let s1 := alloc.vec.Vec.deref parties
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) slots s
    let v ← shamir.lagrange fieldScalarInst s1 t
    let weights1 ← alloc.vec.Vec.push weights v
    ok (cont (iter1, weights1))

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::new]: loop 0:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.slots.SlotReader.new_loop
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec F)
  (slots : alloc.vec.Vec F) (weights : alloc.vec.Vec (alloc.vec.Vec F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec F))
  := do
  loop
    (fun (iter1, weights1) => packed.slots.SlotReader.new_loop.body
      fieldScalarInst parties slots iter1 weights1)
    (iter, weights)

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::new]:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
def _root_.moulin_majority_full.packed.slots.SlotReader.new
  {F : Type} (fieldScalarInst : field.Scalar F) (shape : packed.shape.Shape) :
  Result (packed.slots.SlotReader F)
  := do
  let s ← packed.shape.Shape.impl.parties shape
  let parties ← shamir.numbers fieldScalarInst s
  let slots ← packed.shape.Shape.slot_points fieldScalarInst shape
  let i := alloc.vec.Vec.len slots
  let weights := alloc.vec.Vec.with_capacity (alloc.vec.Vec F) i
  let i1 := alloc.vec.Vec.len slots
  let weights1 ←
    packed.slots.SlotReader.new_loop fieldScalarInst
      { start := 0#usize, «end» := i1 } parties slots weights
  ok { weights := weights1 }

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::fold]: loop body 0:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.slots.SlotReader.fold_loop0.body
  {F : Type} (v : alloc.vec.Vec (alloc.vec.Vec F)) (place : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (weight : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some s =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        F)) v s
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) v1 place
    let weight1 ← alloc.vec.Vec.push weight t
    ok (cont (iter1, weight1))

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::fold]: loop 0:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.slots.SlotReader.fold_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec F)) (place : Std.Usize)
  (weight : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, weight1) => packed.slots.SlotReader.fold_loop0.body v place
      iter1 weight1)
    (iter, weight)

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::fold]: loop body 2:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.slots.SlotReader.fold_loop1_loop0.body
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (k : Std.Usize) (weight : alloc.vec.Vec F) (v : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let i ← k * v
    let i1 ← i + s
    let t ← Slice.index_usize sums i1
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice F) weight s
    let t2 ← Slice.index_usize values v
    let t3 ← fieldScalarInst.coreopsarithMulInst.mul t1 t2
    let t4 ← fieldScalarInst.coreopsarithAddInst.add t t3
    let i2 ← k * v
    let i3 ← i2 + s
    let s1 ← Slice.update sums i3 t4
    ok (cont (iter1, s1))

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::fold]: loop 2:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.slots.SlotReader.fold_loop1_loop0
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) (sums : Slice F)
  (k : Std.Usize) (weight : alloc.vec.Vec F) (v : Std.Usize) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, sums1) => packed.slots.SlotReader.fold_loop1_loop0.body
      fieldScalarInst values k weight v iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::fold]: loop body 1:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.slots.SlotReader.fold_loop1.body
  {F : Type} (fieldScalarInst : field.Scalar F) (values : Slice F)
  (k : Std.Usize) (weight : alloc.vec.Vec F)
  (iter : core.ops.range.Range Std.Usize) (sums : Slice F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice F)) (Slice F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some v =>
    let sums1 ←
      packed.slots.SlotReader.fold_loop1_loop0 fieldScalarInst
        { start := 0#usize, «end» := k } values sums k weight v
    ok (cont (iter1, sums1))

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::fold]: loop 1:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.slots.SlotReader.fold_loop1
  {F : Type} (fieldScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (values : Slice F) (sums : Slice F)
  (k : Std.Usize) (weight : alloc.vec.Vec F) :
  Result (Slice F)
  := do
  loop
    (fun (iter1, sums1) => packed.slots.SlotReader.fold_loop1.body
      fieldScalarInst values k weight iter1 sums1)
    (iter, sums)

/-- [moulin_majority_full::packed::slots::{moulin_majority_full::packed::slots::SlotReader<F>}::fold]:
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
def _root_.moulin_majority_full.packed.slots.SlotReader.fold
  {F : Type} (fieldScalarInst : field.Scalar F)
  (self : packed.slots.SlotReader F) (place : Std.Usize) (values : Slice F)
  (sums : Slice F) :
  Result (Slice F)
  := do
  let k := alloc.vec.Vec.len self.weights
  let left_val := Slice.len sums
  let i := Slice.len values
  let right_val ← i * k
  if left_val = right_val
  then
    let weight := alloc.vec.Vec.with_capacity F k
    let weight1 ←
      packed.slots.SlotReader.fold_loop0 { start := 0#usize, «end» := k }
        self.weights place weight
    let i1 := Slice.len values
    packed.slots.SlotReader.fold_loop1 fieldScalarInst
      { start := 0#usize, «end» := i1 } values sums k weight1
  else
    let _ ←
      core.fmt.Arguments.from_str (Rust.toStr
        "the slots of each value have a place")
    fail panic

end moulin_majority_full
