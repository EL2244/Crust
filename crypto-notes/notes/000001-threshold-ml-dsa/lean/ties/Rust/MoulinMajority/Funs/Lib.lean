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

/-- [moulin_majority::require]:
    Source: 'moulin/majority/src/lib.rs' -/
def require
  (holds : Bool) (abort : Abort) : Result (core.result.Result Unit Abort) := do
  if holds
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err abort)

/-- [moulin_majority::{impl core::clone::Clone for moulin_majority::Abort}::clone]:
    Source: 'moulin/majority/src/lib.rs' -/
def _root_.moulin_majority.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [moulin_majority::{impl core::clone::Clone for moulin_majority::Abort}]
    Source: 'moulin/majority/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority::{impl core::marker::Copy for moulin_majority::Abort}]
    Source: 'moulin/majority/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- [moulin_majority::{impl core::fmt::Debug for moulin_majority::Abort}::fmt]:
    Source: 'moulin/majority/src/lib.rs' -/
def _root_.moulin_majority.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | Abort.Task => core.fmt.Formatter.write_str f (Rust.toStr "Task")
  | Abort.OutOfTurn => core.fmt.Formatter.write_str f (Rust.toStr "OutOfTurn")
  | Abort.Malformed => core.fmt.Formatter.write_str f (Rust.toStr "Malformed")
  | Abort.OwnEntryChanged =>
    core.fmt.Formatter.write_str f (Rust.toStr "OwnEntryChanged")
  | Abort.Complaint __self_0 =>
    let __self_01 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugU8) __self_0
    core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Complaint")
      __self_01
  | Abort.FalseTag => core.fmt.Formatter.write_str f (Rust.toStr "FalseTag")
  | Abort.Missing => core.fmt.Formatter.write_str f (Rust.toStr "Missing")
  | Abort.NoSquare => core.fmt.Formatter.write_str f (Rust.toStr "NoSquare")
  | Abort.NoBit => core.fmt.Formatter.write_str f (Rust.toStr "NoBit")
  | Abort.BadCoin => core.fmt.Formatter.write_str f (Rust.toStr "BadCoin")
  | Abort.Inconsistent => core.fmt.Formatter.write_str f (Rust.toStr "Inconsistent")
  | Abort.FalseRelation =>
    core.fmt.Formatter.write_str f (Rust.toStr "FalseRelation")
  | Abort.Spent => core.fmt.Formatter.write_str f (Rust.toStr "Spent")
  | Abort.Retry => core.fmt.Formatter.write_str f (Rust.toStr "Retry")

/-- Trait implementation: [moulin_majority::{impl core::fmt::Debug for moulin_majority::Abort}]
    Source: 'moulin/majority/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [moulin_majority::{impl core::marker::StructuralPartialEq for moulin_majority::Abort}]
    Source: 'moulin/majority/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [moulin_majority::{impl core::cmp::PartialEq<moulin_majority::Abort> for moulin_majority::Abort}::eq]:
    Source: 'moulin/majority/src/lib.rs' -/
def _root_.moulin_majority.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | Abort.Task => ok true
    | Abort.OutOfTurn => ok true
    | Abort.Malformed => ok true
    | Abort.OwnEntryChanged => ok true
    | Abort.Complaint __self_0 =>
      match other with
      | Abort.Task => ok true
      | Abort.OutOfTurn => ok true
      | Abort.Malformed => ok true
      | Abort.OwnEntryChanged => ok true
      | Abort.Complaint __arg1_0 =>
        lift (core.cmp.impls.PartialEqU8.eq __self_0 __arg1_0)
      | Abort.FalseTag => ok true
      | Abort.Missing => ok true
      | Abort.NoSquare => ok true
      | Abort.NoBit => ok true
      | Abort.BadCoin => ok true
      | Abort.Inconsistent => ok true
      | Abort.FalseRelation => ok true
      | Abort.Spent => ok true
      | Abort.Retry => ok true
    | Abort.FalseTag => ok true
    | Abort.Missing => ok true
    | Abort.NoSquare => ok true
    | Abort.NoBit => ok true
    | Abort.BadCoin => ok true
    | Abort.Inconsistent => ok true
    | Abort.FalseRelation => ok true
    | Abort.Spent => ok true
    | Abort.Retry => ok true
  else ok false

/-- Trait implementation: [moulin_majority::{impl core::cmp::PartialEq<moulin_majority::Abort> for moulin_majority::Abort}]
    Source: 'moulin/majority/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [moulin_majority::{impl core::cmp::Eq for moulin_majority::Abort}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/lib.rs' -/
def _root_.moulin_majority.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority::{impl core::cmp::Eq for moulin_majority::Abort}]
    Source: 'moulin/majority/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

end moulin_majority
