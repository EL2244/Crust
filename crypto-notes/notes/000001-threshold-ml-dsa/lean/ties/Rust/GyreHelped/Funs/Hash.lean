-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
import Rust.GyreHelped.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Ext]

/-- [gyre_helped::hash::bytes_of]: loop body 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.hash.bytes_of_loop.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 ← alloc.vec.Vec.push out i2
    let i3 ← Slice.index_usize values i
    let i4 ← i3 >>> 8#i32
    let i5 ← lift (UScalar.cast .U8 i4)
    let out2 ← alloc.vec.Vec.push out1 i5
    let i6 ← Slice.index_usize values i
    let i7 ← i6 >>> 16#i32
    let i8 ← lift (UScalar.cast .U8 i7)
    let out3 ← alloc.vec.Vec.push out2 i8
    ok (cont (iter1, out3))

/-- [gyre_helped::hash::bytes_of]: loop 0:
    Source: 'gyre-helped/src/hash.rs' -/
@[rust_loop]
def _root_.gyre_helped.hash.bytes_of_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => hash.bytes_of_loop.body values iter1 out1)
    (iter, out)

/-- [gyre_helped::hash::bytes_of]:
    Source: 'gyre-helped/src/hash.rs' -/
def _root_.gyre_helped.hash.bytes_of
  (values : Slice Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len values
  let i1 ← 3#usize * i
  let out := alloc.vec.Vec.with_capacity Std.U8 i1
  let i2 := Slice.len values
  hash.bytes_of_loop { start := 0#usize, «end» := i2 } values out

end gyre_helped
