-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::{impl core::clone::Clone for ogive::Abort}::clone]:
    Source: 'ogive/src/lib.rs' -/
def _root_.ogive.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [ogive::{impl core::clone::Clone for ogive::Abort}]
    Source: 'ogive/src/lib.rs' -/
@[reducible]
def _root_.ogive.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ogive::{impl core::marker::Copy for ogive::Abort}]
    Source: 'ogive/src/lib.rs' -/
@[reducible]
def _root_.ogive.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- Trait implementation: [ogive::{impl core::marker::StructuralPartialEq for ogive::Abort}]
    Source: 'ogive/src/lib.rs' -/
@[reducible]
def _root_.ogive.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [ogive::{impl core::cmp::PartialEq<ogive::Abort> for ogive::Abort}::eq]:
    Source: 'ogive/src/lib.rs' -/
def _root_.ogive.Abort.Insts.CoreCmpPartialEqAbort.eq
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
      | Abort.KeyCheck => ok true
    | Abort.Nobody => ok true
    | Abort.Refused => ok true
    | Abort.KeyCheck => ok true
  else ok false

/-- Trait implementation: [ogive::{impl core::cmp::PartialEq<ogive::Abort> for ogive::Abort}]
    Source: 'ogive/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [ogive::{impl core::cmp::Eq for ogive::Abort}::assert_fields_are_eq]:
    Source: 'ogive/src/lib.rs' -/
def _root_.ogive.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::{impl core::cmp::Eq for ogive::Abort}]
    Source: 'ogive/src/lib.rs' -/
@[reducible]
def _root_.ogive.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

end ogive
