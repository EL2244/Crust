-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::code::fixed]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless.code.fixed
  (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out data

/-- [nunatak_stateless::code::string]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless.code.string
  (out : alloc.vec.Vec Std.U8) (data : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len data
  let i1 ← lift (UScalar.cast .U64 i)
  let a ← lift (core.num.U64.to_le_bytes i1)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 data

/-- [nunatak_stateless::code::number]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless.code.number
  (out : alloc.vec.Vec Std.U8) (x : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U32.to_le_bytes x)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [nunatak_stateless::code::same]: loop body 0:
    Source: 'nunatak-stateless/src/code.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.code.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (diff : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done diff)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let diff1 ← lift (diff ||| i3)
    ok (cont (iter1, diff1))

/-- [nunatak_stateless::code::same]: loop 0:
    Source: 'nunatak-stateless/src/code.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.code.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (diff : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, diff1) => code.same_loop.body a b iter1 diff1)
    (iter, diff)

/-- [nunatak_stateless::code::same]:
    Source: 'nunatak-stateless/src/code.rs' -/
def _root_.nunatak_stateless.code.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let diff ← code.same_loop { start := 0#usize, «end» := i2 } a b 0#u8
    ct.open core.core.marker.CopyBool (diff = 0#u8)

end nunatak_stateless
