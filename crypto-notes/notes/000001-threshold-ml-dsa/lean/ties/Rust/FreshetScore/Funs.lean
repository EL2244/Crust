-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FreshetScore.Types
import Rust.FreshetScore.Ext
import Rust.Std.Extra.AbsI16
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet_score

variable [X : Ext]

/-- [freshet::steer::SAFE]
    Source: 'freshet/src/steer.rs' -/
@[global_simps, irreducible]
def _root_.freshet_score.steer.SAFE : Result Std.U16 := 32768#u16 - 5900#u16

/-- [freshet::steer::row_score]: loop body 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop_body]
def _root_.freshet_score.steer.row_score_loop.body
  (w : Array Std.U16 256#usize) (turned : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize) (score : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done score)
  | some j =>
    let i ← Array.index_usize w j
    let i1 ← Slice.index_usize turned j
    let i2 ← lift (core.num.U16.wrapping_add i i1)
    let i3 ← lift (UScalar.hcast .I16 i2)
    let i4 ← core.num.I16.unsigned_abs i3
    let i5 ← steer.SAFE
    let i6 ← lift (core.num.U16.saturating_sub i4 i5)
    let i7 ← i6 >>> 3#i32
    let «over» ← lift (UScalar.cast .U32 i7)
    let i8 ← lift (core.num.U32.wrapping_mul «over» «over»)
    let score1 ← lift (core.num.U32.wrapping_add score i8)
    ok (cont (iter1, score1))

/-- [freshet::steer::row_score]: loop 0:
    Source: 'freshet/src/steer.rs' -/
@[rust_loop]
def _root_.freshet_score.steer.row_score_loop
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U16 256#usize)
  (turned : Slice Std.U16) (score : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, score1) => steer.row_score_loop.body w turned iter1 score1)
    (iter, score)

/-- [freshet::steer::row_score]:
    Source: 'freshet/src/steer.rs' -/
@[reducible]
def _root_.freshet_score.steer.row_score
  (w : Array Std.U16 256#usize) (turned : Slice Std.U16) : Result Std.U32 := do
  steer.row_score_loop { start := 0#usize, «end» := 256#usize } w turned 0#u32

end freshet_score
