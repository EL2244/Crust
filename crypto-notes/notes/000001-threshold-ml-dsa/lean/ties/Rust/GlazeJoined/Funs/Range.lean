-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoined.Types
import Rust.GlazeJoined.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::range::negative]:
    Source: 'glaze/joined/src/range.rs' -/
def _root_.glaze_joined.range.negative (x : Std.I64) : Result Std.I64 := do
  let i ← x >>> 63#i32
  core.hint.black_box i

/-- [glaze_joined::range::weight]:
    Source: 'glaze/joined/src/range.rs' -/
def _root_.glaze_joined.range.weight (range1 : Std.U64) (i : Std.Usize) : Result Std.U64 := do
  let i1 ← 1#u64 <<< i
  let i2 ← range1 + i1
  let i3 ← i + 1#usize
  i2 >>> i3

/-- [glaze_joined::range::split]: loop body 0:
    Source: 'glaze/joined/src/range.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.range.split_loop.body
  (range1 : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U8) (left : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.I64) ((Slice Std.U8) × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, left))
  | some i =>
    let i1 ← range.weight range1 i
    let w ← lift (UScalar.hcast .I64 i1)
    let i2 ← lift (core.num.I64.wrapping_sub left w)
    let i3 ← range.negative i2
    let i4 ← lift (~~~ i3)
    let i5 ← -. w
    let i6 ← range.negative i5
    let take ← lift (i4 &&& i6)
    let i7 ← lift (w &&& take)
    let left1 ← lift (core.num.I64.wrapping_sub left i7)
    let i8 ← lift (take &&& 1#i64)
    let i9 ← lift (IScalar.hcast .U8 i8)
    let s ← Slice.update out i i9
    ok (cont (iter1, s, left1))

/-- [glaze_joined::range::split]: loop 0:
    Source: 'glaze/joined/src/range.rs' -/
@[rust_loop]
def _root_.glaze_joined.range.split_loop
  (iter : core.ops.range.Range Std.Usize) (range1 : Std.U64)
  (out : Slice Std.U8) (left : Std.I64) :
  Result ((Slice Std.U8) × Std.I64)
  := do
  loop
    (fun (iter1, out1, left1) => range.split_loop.body range1 iter1 out1 left1)
    (iter, out, left)

/-- [glaze_joined::range::split]:
    Source: 'glaze/joined/src/range.rs' -/
def _root_.glaze_joined.range.split
  (x : Std.I64) (range1 : Std.U64) (out : Slice Std.U8) :
  Result (Std.U64 × (Slice Std.U8))
  := do
  let i := Slice.len out
  let (out1, left) ←
    range.split_loop { start := 0#usize, «end» := i } range1 out x
  let i1 ← lift (IScalar.hcast .U64 left)
  ok (i1, out1)

end glaze_joined
