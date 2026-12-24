-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::wire::same]: loop body 0:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.wire.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← Slice.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let differ1 ← lift (differ ||| i3)
    ok (cont (iter1, differ1))

/-- [gyre_helped::wire::same]: loop 0:
    Source: 'gyre-helped/src/wire.rs' -/
@[rust_loop]
def _root_.gyre_helped.wire.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => wire.same_loop.body a b iter1 differ1)
    (iter, differ)

/-- [gyre_helped::wire::same]:
    Source: 'gyre-helped/src/wire.rs' -/
def _root_.gyre_helped.wire.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let differ ← wire.same_loop { start := 0#usize, «end» := i2 } a b 0#u8
    ct.open core.core.marker.CopyBool (differ = 0#u8)

end gyre_helped
