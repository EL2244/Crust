-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.AllLive.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::{impl core::clone::Clone for all_live::Abort}::clone]:
    Source: 'all-live/src/lib.rs' -/
def _root_.all_live.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [all_live::{impl core::clone::Clone for all_live::Abort}]
    Source: 'all-live/src/lib.rs' -/
@[reducible]
def _root_.all_live.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [all_live::{impl core::marker::Copy for all_live::Abort}]
    Source: 'all-live/src/lib.rs' -/
@[reducible]
def _root_.all_live.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- Trait implementation: [all_live::{impl core::marker::StructuralPartialEq for all_live::Abort}]
    Source: 'all-live/src/lib.rs' -/
@[reducible]
def _root_.all_live.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [all_live::{impl core::cmp::PartialEq<all_live::Abort> for all_live::Abort}::eq]:
    Source: 'all-live/src/lib.rs' -/
def _root_.all_live.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | Abort.Malformed => ok true
    | Abort.Coordinator => ok true
    | Abort.Party __self_0 =>
      match other with
      | Abort.Malformed => ok true
      | Abort.Coordinator => ok true
      | Abort.Party __arg1_0 =>
        lift (core.cmp.impls.PartialEqU16.eq __self_0 __arg1_0)
      | Abort.Nobody => ok true
      | Abort.Refused => ok true
    | Abort.Nobody => ok true
    | Abort.Refused => ok true
  else ok false

/-- Trait implementation: [all_live::{impl core::cmp::PartialEq<all_live::Abort> for all_live::Abort}]
    Source: 'all-live/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [all_live::{impl core::cmp::Eq for all_live::Abort}::assert_fields_are_eq]:
    Source: 'all-live/src/lib.rs' -/
def _root_.all_live.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [all_live::{impl core::cmp::Eq for all_live::Abort}]
    Source: 'all-live/src/lib.rs' -/
@[reducible]
def _root_.all_live.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [all_live::{impl core::fmt::Debug for all_live::Abort}::fmt]:
    Source: 'all-live/src/lib.rs' -/
def _root_.all_live.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | Abort.Malformed => core.fmt.Formatter.write_str f (Rust.toStr "Malformed")
  | Abort.Coordinator => core.fmt.Formatter.write_str f (Rust.toStr "Coordinator")
  | Abort.Party __self_0 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU16) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Party") __self_01
  | Abort.Nobody => core.fmt.Formatter.write_str f (Rust.toStr "Nobody")
  | Abort.Refused => core.fmt.Formatter.write_str f (Rust.toStr "Refused")

/-- Trait implementation: [all_live::{impl core::fmt::Debug for all_live::Abort}]
    Source: 'all-live/src/lib.rs' -/
@[reducible]
def _root_.all_live.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

end all_live
