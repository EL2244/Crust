-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.BooleanPlain
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::boolean::table::at]:
    Source: 'aggregate/flat-verify/src/boolean/table.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.table.at
  (row : Slice e.E) (column : Slice e.E) (lambda : e.E) : Result e.E := do
  let e1 ← e.E.plus_one lambda
  let s ← ext.slot_terms ()
  let v ← joined e.E.Insts.CoreMarkerCopy row column
  let s1 := alloc.vec.Vec.deref v
  let e2 ← boolean.plain.extension s s1
  let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
  let e4 ← e.eq_at column 0#usize
  let e5 ← e.E.Insts.CoreOpsArithMulEE.mul lambda e4
  let s2 ← ext.slot_constants ()
  let e6 ← boolean.plain.extension s2 row
  let e7 ← e.E.Insts.CoreOpsArithMulEE.mul e5 e6
  e.E.Insts.CoreOpsArithAddEE.add e3 e7

end aggregate_flat_verify_registered
