-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::joined]:
    Source: 'aggregate/flat-verify/src/lib.rs' -/
def joined
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (a : Slice T)
  (b : Slice T) :
  Result (alloc.vec.Vec T)
  := do
  let out ← alloc.slice.Slice.to_vec coremarkerCopyInst.cloneInst a
  alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst out b

/-- [aggregate_flat_verify_registered::need]:
    Source: 'aggregate/flat-verify/src/lib.rs' -/
def need
  (ok1 : Bool) (what : check.Check) :
  Result (core.result.Result Unit Refusal)
  := do
  if ok1
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err what)

/-- [aggregate_flat_verify_registered::need_equal]:
    Source: 'aggregate/flat-verify/src/lib.rs' -/
def need_equal
  (a : e.E) (b : e.E) (what : check.Check) :
  Result (core.result.Result Unit Refusal)
  := do
  let b1 ← e.E.Insts.CoreCmpPartialEqE.eq a b
  need b1 what

/-- [aggregate_flat_verify_registered::{impl core::convert::From<aggregate_flat_verify_registered::Refusal> for aggregate_flat_verify_registered::Refused}::from]:
    Source: 'aggregate/flat-verify/src/lib.rs' -/
def _root_.aggregate_flat_verify_registered.Refused.Insts.CoreConvertFromRefusal.from
  (r : Refusal) : Result Refused := do
  ok (Refused.Proof r)

/-- Trait implementation: [aggregate_flat_verify_registered::{impl core::convert::From<aggregate_flat_verify_registered::Refusal> for aggregate_flat_verify_registered::Refused}]
    Source: 'aggregate/flat-verify/src/lib.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.Refused.Insts.CoreConvertFromRefusal : core.convert.From Refused Refusal
  := {
  «from» := Refused.Insts.CoreConvertFromRefusal.from
}

end aggregate_flat_verify_registered
