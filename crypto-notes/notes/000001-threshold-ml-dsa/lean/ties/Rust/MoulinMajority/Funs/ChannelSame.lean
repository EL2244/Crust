-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::channel::same]: loop body 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.channel.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (differ : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done differ)
  | some k =>
    let i ← Slice.index_usize a k
    let i1 ← Slice.index_usize b k
    let i2 ← lift (i ^^^ i1)
    let differ1 ← lift (differ ||| i2)
    ok (cont (iter1, differ1))

/-- [moulin_majority::channel::same]: loop 0:
    Source: 'moulin/majority/src/channel.rs' -/
@[rust_loop]
def _root_.moulin_majority.channel.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  (differ : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, differ1) => channel.same_loop.body a b iter1 differ1)
    (iter, differ)

/-- [moulin_majority::channel::same]:
    Source: 'moulin/majority/src/channel.rs' -/
def _root_.moulin_majority.channel.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  let differ ← lift (UScalar.cast_fromBool .U8 (i != i1))
  let i2 := Slice.len a
  let i3 := Slice.len b
  let i4 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i2 i3
  let differ1 ← channel.same_loop { start := 0#usize, «end» := i4 } a b differ
  let i5 ← core.hint.black_box differ1
  ct.open core.core.marker.CopyBool (i5 = 0#u8)

end moulin_majority
