-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::message::OF_GIFT]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_GIFT : Std.U8 := 23#u8

/-- [gyre::message::OF_PURPOSE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_PURPOSE : Std.U8 := 1#u8

/-- [gyre::message::OF_RECORD]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_RECORD : Std.U8 := 2#u8

/-- [gyre::message::OF_KEY]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_KEY : Std.U8 := 4#u8

/-- [gyre::message::OF_APPROVAL]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_APPROVAL : Std.U8 := 21#u8

/-- [gyre::message::APPROVAL]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.APPROVAL : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 97#u8, 112#u8, 112#u8, 114#u8,
      111#u8, 118#u8, 97#u8, 108#u8
      ])

/-- [gyre::message::SIGN_APPROVED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.SIGN_APPROVED : Std.U8 := 10#u8

/-- [gyre::message::SIGN]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.SIGN : Std.U8 := 7#u8

/-- [gyre::message::COMPLAINT]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.COMPLAINT : Std.U8 := 3#u8

/-- [gyre::message::ECHOED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ECHOED : Std.U8 := 5#u8

/-- [gyre::message::TAGS]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.TAGS : Std.U8 := 4#u8

/-- [gyre::message::OF_BODY]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_BODY : Std.U8 := 19#u8

/-- [gyre::message::ON_VOTE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ON_VOTE : Std.U8 := 7#u8

/-- [gyre::message::ON_THIRD]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ON_THIRD : Std.U8 := 6#u8

/-- [gyre::message::ON_SECOND]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ON_SECOND : Std.U8 := 5#u8

/-- [gyre::message::ON_FIRST]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ON_FIRST : Std.U8 := 4#u8

/-- [gyre::message::ON_USE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ON_USE : Std.U8 := 3#u8

/-- [gyre::message::ON_ENDS]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ON_ENDS : Std.U8 := 2#u8

/-- [gyre::message::ON_VIEW]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ON_VIEW : Std.U8 := 1#u8

/-- [gyre::message::OF_STATEMENT]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_STATEMENT : Std.U8 := 17#u8

/-- [gyre::message::OBJECTED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OBJECTED : Std.U8 := 11#u8

/-- [gyre::message::OBJECT]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OBJECT : Std.U8 := 11#u8

/-- [gyre::message::OF_OBJECTION]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_OBJECTION : Std.U8 := 11#u8

/-- [gyre::message::OBJECTION]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.OBJECTION : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 111#u8, 98#u8, 106#u8, 101#u8,
      99#u8, 116#u8, 105#u8, 111#u8, 110#u8
      ])

/-- [gyre::message::VOTE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.VOTE : Std.U8 := 8#u8

/-- [gyre::message::OF_TASK]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_TASK : Std.U8 := 7#u8

/-- [gyre::message::OF_GIVEN]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_GIVEN : Std.U8 := 22#u8

/-- [gyre::message::GIVEN]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.GIVEN : Slice Std.U8 :=
  Array.to_slice
    (Array.make 10#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 103#u8, 105#u8, 118#u8, 101#u8,
      110#u8
      ])

/-- [gyre::message::GIVE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.GIVE : Std.U8 := 8#u8

/-- [gyre::message::OF_CERTIFICATE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_CERTIFICATE : Std.U8 := 6#u8

/-- [gyre::message::OF_SHARING]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_SHARING : Std.U8 := 5#u8

/-- [gyre::message::DONE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.DONE : Std.U8 := 7#u8

/-- [gyre::message::CERTIFICATE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.CERTIFICATE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 16#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 99#u8, 101#u8, 114#u8, 116#u8,
      105#u8, 102#u8, 105#u8, 99#u8, 97#u8, 116#u8, 101#u8
      ])

/-- [gyre::message::OPENED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OPENED : Std.U8 := 6#u8

/-- [gyre::message::SHARES]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.SHARES : Std.U8 := 5#u8

/-- [gyre::message::MASK]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.MASK : Std.U8 := 10#u8

/-- [gyre::message::SIGNED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.SIGNED : Std.U8 := 15#u8

/-- [gyre::message::OF_REPLY]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_REPLY : Std.U8 := 24#u8

/-- [gyre::message::SEEN]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.SEEN : Std.U8 := 9#u8

/-- [gyre::message::LACK]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.LACK : Std.U8 := 13#u8

/-- [gyre::message::OF_IDENTITY]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_IDENTITY : Std.U8 := 10#u8

/-- [gyre::message::STATEMENT]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.STATEMENT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 115#u8, 116#u8, 97#u8, 116#u8,
      101#u8, 109#u8, 101#u8, 110#u8, 116#u8
      ])

/-- [gyre::message::ATTESTED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ATTESTED : Std.U8 := 14#u8

/-- [gyre::message::ATTEST]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ATTEST : Std.U8 := 13#u8

/-- [gyre::message::OF_LINK_KEY]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_LINK_KEY : Std.U8 := 9#u8

/-- [gyre::message::OF_REQUEST]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_REQUEST : Std.U8 := 20#u8

/-- [gyre::message::SEED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.SEED : Std.U8 := 6#u8

/-- [gyre::message::SUMS]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.SUMS : Std.U8 := 3#u8

/-- [gyre::message::CHALLENGE]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.CHALLENGE : Std.U8 := 14#u8

/-- [gyre::message::PARTS]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.PARTS : Std.U8 := 2#u8

/-- [gyre::message::OF_GROUP]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_GROUP : Std.U8 := 18#u8

/-- [gyre::message::OF_MATRIX]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_MATRIX : Std.U8 := 8#u8

/-- [gyre::message::TEST]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.TEST : Std.U8 := 2#u8

/-- [gyre::message::OF_DEALING]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_DEALING : Std.U8 := 15#u8

/-- [gyre::message::ANSWER]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ANSWER : Std.U8 := 12#u8

/-- [gyre::message::HEADER]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.HEADER : Slice Std.U8 :=
  Array.to_slice
    (Array.make 11#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 104#u8, 101#u8, 97#u8, 100#u8,
      101#u8, 114#u8
      ])

/-- [gyre::message::OF_HEADER]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_HEADER : Std.U8 := 14#u8

/-- [gyre::message::OF_PARCEL]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_PARCEL : Std.U8 := 16#u8

/-- [gyre::message::DEAL]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.DEAL : Std.U8 := 1#u8

/-- [gyre::message::OF_BATCH]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_BATCH : Std.U8 := 13#u8

/-- [gyre::message::HELLO]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.HELLO : Slice Std.U8 :=
  Array.to_slice
    (Array.make 10#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 104#u8, 101#u8, 108#u8, 108#u8,
      111#u8
      ])

/-- [gyre::message::OF_HELLO]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_HELLO : Std.U8 := 12#u8

/-- [gyre::message::OF_LINK]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_LINK : Std.U8 := 3#u8

/-- [gyre::message::LINK]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.LINK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 9#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 108#u8, 105#u8, 110#u8, 107#u8
      ])

/-- [gyre::message::START]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.START : Std.U8 := 1#u8

/-- [gyre::message::VOTED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.VOTED : Std.U8 := 9#u8

/-- [gyre::message::ANSWERED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.ANSWERED : Std.U8 := 12#u8

/-- [gyre::message::AGAIN]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.AGAIN : Std.U8 := 4#u8

/-- [gyre::message::OF_RECEIPT]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_RECEIPT : Std.U8 := 25#u8

/-- [gyre::message::OF_STORED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible] def _root_.gyre.message.OF_STORED : Std.U8 := 26#u8

/-- [gyre::message::STORED]
    Source: 'gyre/src/message.rs' -/
@[global_simps, irreducible]
def _root_.gyre.message.STORED : Slice Std.U8 :=
  Array.to_slice
    (Array.make 11#usize [
      103#u8, 121#u8, 114#u8, 101#u8, 47#u8, 115#u8, 116#u8, 111#u8, 114#u8,
      101#u8, 100#u8
      ])

/-- [gyre::message::{impl core::clone::Clone for gyre::message::Abort}::clone]:
    Source: 'gyre/src/message.rs' -/
def _root_.gyre.message.Abort.Insts.CoreCloneClone.clone
  (self : message.Abort) : Result message.Abort := do
  ok self

/-- Trait implementation: [gyre::message::{impl core::clone::Clone for gyre::message::Abort}]
    Source: 'gyre/src/message.rs' -/
@[reducible]
def _root_.gyre.message.Abort.Insts.CoreCloneClone : core.clone.Clone message.Abort := {
  clone := message.Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::message::{impl core::marker::Copy for gyre::message::Abort}]
    Source: 'gyre/src/message.rs' -/
@[reducible]
def _root_.gyre.message.Abort.Insts.CoreMarkerCopy : core.marker.Copy message.Abort := {
  cloneInst := message.Abort.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre::message::{impl core::marker::StructuralPartialEq for gyre::message::Abort}]
    Source: 'gyre/src/message.rs' -/
@[reducible]
def _root_.gyre.message.Abort.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq message.Abort := {
}

/-- [gyre::message::{impl core::cmp::PartialEq<gyre::message::Abort> for gyre::message::Abort}::eq]:
    Source: 'gyre/src/message.rs' -/
def _root_.gyre.message.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : message.Abort) (other : message.Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre::message::{impl core::cmp::PartialEq<gyre::message::Abort> for gyre::message::Abort}]
    Source: 'gyre/src/message.rs' -/
@[reducible]
impl_def message.Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq
  message.Abort message.Abort := {
  eq := message.Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default
    message.Abort.Insts.CoreCmpPartialEqAbort
}

/-- [gyre::message::{impl core::cmp::Eq for gyre::message::Abort}::assert_fields_are_eq]:
    Source: 'gyre/src/message.rs' -/
def _root_.gyre.message.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : message.Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre::message::{impl core::cmp::Eq for gyre::message::Abort}]
    Source: 'gyre/src/message.rs' -/
@[reducible]
def _root_.gyre.message.Abort.Insts.CoreCmpEq : core.cmp.Eq message.Abort := {
  partialEqInst := message.Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := message.Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre::message::{impl core::fmt::Debug for gyre::message::Abort}::fmt]:
    Source: 'gyre/src/message.rs' -/
def _root_.gyre.message.Abort.Insts.CoreFmtDebug.fmt
  (self : message.Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | message.Abort.Malformed =>
    core.fmt.Formatter.write_str f (Rust.toStr "Malformed")
  | message.Abort.OutOfTurn =>
    core.fmt.Formatter.write_str f (Rust.toStr "OutOfTurn")
  | message.Abort.TooFew => core.fmt.Formatter.write_str f (Rust.toStr "TooFew")
  | message.Abort.NotApproved =>
    core.fmt.Formatter.write_str f (Rust.toStr "NotApproved")

/-- Trait implementation: [gyre::message::{impl core::fmt::Debug for gyre::message::Abort}]
    Source: 'gyre/src/message.rs' -/
@[reducible]
def _root_.gyre.message.Abort.Insts.CoreFmtDebug : core.fmt.Debug message.Abort := {
  fmt := message.Abort.Insts.CoreFmtDebug.fmt
}

end gyre
