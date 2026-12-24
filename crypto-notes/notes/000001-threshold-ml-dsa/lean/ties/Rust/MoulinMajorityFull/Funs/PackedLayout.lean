-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Hadamard
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::layout::filled]: loop body 0:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.layout.filled_loop.body
  {F : Type} (places : Slice Std.Usize) (x : Slice F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let t ← Slice.index_usize x i
    let i1 ← Slice.index_usize places i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice F) out i1
    let out1 := index_mut_back t
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::layout::filled]: loop 0:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.layout.filled_loop
  {F : Type} (iter : core.ops.range.Range Std.Usize) (places : Slice Std.Usize)
  (x : Slice F) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.layout.filled_loop.body places x iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::layout::filled]:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
def _root_.moulin_majority_full.packed.layout.filled
  {F : Type} (fieldScalarInst : field.Scalar F) (count : Std.Usize)
  (places : Slice Std.Usize) (x : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let left_val := Slice.len places
  let right_val := Slice.len x
  if left_val = right_val
  then
    let t ← fieldScalarInst.ZERO
    let out ←
      alloc.vec.from_elem fieldScalarInst.coremarkerCopyInst.cloneInst t count
    let i := Slice.len places
    packed.layout.filled_loop { start := 0#usize, «end» := i } places x out
  else
    let _ ← core.fmt.Arguments.from_str (Rust.toStr "each value has a place")
    fail panic

/-- [moulin_majority_full::packed::layout::unit_place]:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
def _root_.moulin_majority_full.packed.layout.unit_place
  (k : Std.Usize) (y : Std.Usize) : Result Std.Usize := do
  let c ← core.num.Usize.div_ceil hadamard.SYLVESTER k
  let i ← c * k
  let p ← y % i
  let i1 ← y - p
  let i2 ← p % c
  let i3 ← k * i2
  let i4 ← i1 + i3
  let i5 ← p / c
  i4 + i5

/-- [moulin_majority_full::packed::layout::by_coefficient]: loop body 1:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.layout.by_coefficient_loop0_loop0.body
  {F : Type} (k : Std.Usize) (x : Slice F) (size : Std.Usize) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← size * u
    let i1 ← i + p
    let i2 ← packed.layout.unit_place k i1
    let t ← Slice.index_usize x i2
    let out1 ← alloc.vec.Vec.push out t
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::layout::by_coefficient]: loop 1:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.layout.by_coefficient_loop0_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (x : Slice F) (size : Std.Usize) (out : alloc.vec.Vec F) (u : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.layout.by_coefficient_loop0_loop0.body k x
      size u iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::layout::by_coefficient]: loop body 0:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.packed.layout.by_coefficient_loop0.body
  {F : Type} (k : Std.Usize) (x : Slice F) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec F))
    (alloc.vec.Vec F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some u =>
    let out1 ←
      packed.layout.by_coefficient_loop0_loop0
        { start := 0#usize, «end» := hadamard.SYLVESTER } k x size out u
    ok (cont (iter1, out1))

/-- [moulin_majority_full::packed::layout::by_coefficient]: loop 0:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.packed.layout.by_coefficient_loop0
  {F : Type} (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (x : Slice F) (size : Std.Usize) (out : alloc.vec.Vec F) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (iter1, out1) => packed.layout.by_coefficient_loop0.body k x size
      iter1 out1)
    (iter, out)

/-- [moulin_majority_full::packed::layout::by_coefficient]:
    Source: 'moulin/majority-full/src/packed/layout.rs' -/
def _root_.moulin_majority_full.packed.layout.by_coefficient
  {F : Type} (fieldScalarInst : field.Scalar F) (k : Std.Usize) (x : Slice F) :
  Result (alloc.vec.Vec F)
  := do
  let i ← core.num.Usize.div_ceil hadamard.SYLVESTER k
  let size ← i * k
  let i1 := Slice.len x
  let left_val ← i1 % size
  if left_val = 0#usize
  then
    let i2 := Slice.len x
    let i3 ← i2 / size
    let i4 ← i3 * hadamard.SYLVESTER
    let out := alloc.vec.Vec.with_capacity F i4
    let i5 := Slice.len x
    let i6 ← i5 / size
    packed.layout.by_coefficient_loop0 { start := 0#usize, «end» := i6 } k x
      size out
  else
    let _ ← core.fmt.Arguments.from_str (Rust.toStr "a reveal holds whole units")
    fail panic

end moulin_majority_full
