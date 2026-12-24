-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLasting.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLasting.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::error::{impl core::clone::Clone for glaze_lasting::error::Abort}::clone]:
    Source: 'glaze/lasting/src/error.rs' -/
def _root_.glaze_lasting.error.Abort.Insts.CoreCloneClone.clone
  (self : error.Abort) : Result error.Abort := do
  ok self

/-- Trait implementation: [glaze_lasting::error::{impl core::clone::Clone for glaze_lasting::error::Abort}]
    Source: 'glaze/lasting/src/error.rs' -/
@[reducible]
def _root_.glaze_lasting.error.Abort.Insts.CoreCloneClone : core.clone.Clone error.Abort := {
  clone := error.Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::error::{impl core::marker::Copy for glaze_lasting::error::Abort}]
    Source: 'glaze/lasting/src/error.rs' -/
@[reducible]
def _root_.glaze_lasting.error.Abort.Insts.CoreMarkerCopy : core.marker.Copy error.Abort := {
  cloneInst := error.Abort.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting::error::{impl core::marker::StructuralPartialEq for glaze_lasting::error::Abort}]
    Source: 'glaze/lasting/src/error.rs' -/
@[reducible]
def _root_.glaze_lasting.error.Abort.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq error.Abort := {
}

/-- [glaze_lasting::error::{impl core::cmp::PartialEq<glaze_lasting::error::Abort> for glaze_lasting::error::Abort}::eq]:
    Source: 'glaze/lasting/src/error.rs' -/
def _root_.glaze_lasting.error.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : error.Abort) (other : error.Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | error.Abort.Engine __self_0 =>
      match other with
      | error.Abort.Engine __arg1_0 =>
        moulin_mpc.error.Abort.Insts.CoreCmpPartialEqAbort.eq __self_0 __arg1_0
      | error.Abort.Task => ok true
      | error.Abort.Form => ok true
      | error.Abort.State => ok true
      | error.Abort.Bytes => ok true
      | error.Abort.Tag => ok true
      | error.Abort.Opening => ok true
      | error.Abort.Marked => ok true
      | error.Abort.Unwritten => ok true
      | error.Abort.Column => ok true
      | error.Abort.Matrix => ok true
      | error.Abort.OwnProjection => ok true
      | error.Abort.Projection => ok true
      | error.Abort.Early => ok true
      | error.Abort.Square => ok true
      | error.Abort.LaneBound => ok true
      | error.Abort.LaneClass => ok true
      | error.Abort.Transfer => ok true
      | error.Abort.Tie => ok true
      | error.Abort.Proof => ok true
      | error.Abort.Nobody => ok true
      | error.Abort.Faulty => ok true
    | error.Abort.Task => ok true
    | error.Abort.Form => ok true
    | error.Abort.State => ok true
    | error.Abort.Bytes => ok true
    | error.Abort.Tag => ok true
    | error.Abort.Opening => ok true
    | error.Abort.Marked => ok true
    | error.Abort.Unwritten => ok true
    | error.Abort.Column => ok true
    | error.Abort.Matrix => ok true
    | error.Abort.OwnProjection => ok true
    | error.Abort.Projection => ok true
    | error.Abort.Early => ok true
    | error.Abort.Square => ok true
    | error.Abort.LaneBound => ok true
    | error.Abort.LaneClass => ok true
    | error.Abort.Transfer => ok true
    | error.Abort.Tie => ok true
    | error.Abort.Proof => ok true
    | error.Abort.Nobody => ok true
    | error.Abort.Faulty => ok true
  else ok false

/-- Trait implementation: [glaze_lasting::error::{impl core::cmp::PartialEq<glaze_lasting::error::Abort> for glaze_lasting::error::Abort}]
    Source: 'glaze/lasting/src/error.rs' -/
@[reducible]
def _root_.glaze_lasting.error.Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq error.Abort
  error.Abort := {
  eq := error.Abort.Insts.CoreCmpPartialEqAbort.eq
}

/-- [glaze_lasting::error::{impl core::cmp::Eq for glaze_lasting::error::Abort}::assert_fields_are_eq]:
    Source: 'glaze/lasting/src/error.rs' -/
def _root_.glaze_lasting.error.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : error.Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting::error::{impl core::cmp::Eq for glaze_lasting::error::Abort}]
    Source: 'glaze/lasting/src/error.rs' -/
@[reducible]
def _root_.glaze_lasting.error.Abort.Insts.CoreCmpEq : core.cmp.Eq error.Abort := {
  partialEqInst := error.Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := error.Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting::error::{impl core::convert::From<moulin_mpc::error::Abort> for glaze_lasting::error::Abort}::from]:
    Source: 'glaze/lasting/src/error.rs' -/
def _root_.glaze_lasting.error.Abort.Insts.CoreConvertFromAbort.from
  (why : moulin_mpc.error.Abort) : Result error.Abort := do
  ok (error.Abort.Engine why)

/-- Trait implementation: [glaze_lasting::error::{impl core::convert::From<moulin_mpc::error::Abort> for glaze_lasting::error::Abort}]
    Source: 'glaze/lasting/src/error.rs' -/
@[reducible]
def _root_.glaze_lasting.error.Abort.Insts.CoreConvertFromAbort : core.convert.From error.Abort
  moulin_mpc.error.Abort := {
  «from» := error.Abort.Insts.CoreConvertFromAbort.from
}

/-- [glaze_lasting::error::check]:
    Source: 'glaze/lasting/src/error.rs' -/
def _root_.glaze_lasting.error.check
  (why : error.Abort) (holds : Bool) :
  Result (core.result.Result Unit error.Abort)
  := do
  let b ← ct.open core.core.marker.CopyBool holds
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err why)

end glaze_lasting
