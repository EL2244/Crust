-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::{impl core::clone::Clone for nunatak::Roles}::clone]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.Insts.CoreCloneClone.clone (self : Roles) : Result Roles := do
  ok self

/-- [nunatak::{impl core::fmt::Debug for nunatak::Roles}::fmt]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.Insts.CoreFmtDebug.fmt
  (self : Roles) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn := Dyn.mk _ core.fmt.DebugUsize self.dealer
  let dyn1 := Dyn.mk _ core.fmt.DebugUsize self.first
  let dyn2 := Dyn.mk _ (core.fmt.DebugShared core.fmt.DebugUsize) self.second
  core.fmt.Formatter.debug_struct_field3_finish f (Rust.toStr "Roles") (Rust.toStr
    "dealer") dyn (Rust.toStr "first") dyn1 (Rust.toStr "second") dyn2

/-- Trait implementation: [nunatak::{impl core::fmt::Debug for nunatak::Roles}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Roles.Insts.CoreFmtDebug : core.fmt.Debug Roles := {
  fmt := Roles.Insts.CoreFmtDebug.fmt
}

/-- [nunatak::{impl core::cmp::PartialEq<nunatak::Roles> for nunatak::Roles}::eq]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.Insts.CoreCmpPartialEqRoles.eq
  (self : Roles) (other : Roles) : Result Bool := do
  if self.dealer = other.dealer
  then
    if self.first = other.first
    then ok (self.second = other.second)
    else ok false
  else ok false

/-- [nunatak::{nunatak::Roles}::byte]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.byte (self : Roles) : Result Std.U8 := do
  let i ← 3#usize * self.dealer
  let i1 ← i + self.first
  ok (UScalar.cast .U8 i1)

/-- [nunatak::{nunatak::Roles}::valid]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.valid (self : Roles) : Result Bool := do
  if self.dealer < 3#usize
  then
    if self.first < 3#usize
    then
      if self.second < 3#usize
      then
        if self.dealer != self.first
        then
          if self.dealer != self.second
          then ok (self.first != self.second)
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [nunatak::{nunatak::Roles}::new]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.new
  (dealer : Std.Usize) (first : Std.Usize) (second : Std.Usize) :
  Result (Option Roles)
  := do
  let b ← Roles.valid { dealer, first, second }
  if b
  then ok (some { dealer, first, second })
  else ok none

/-- [nunatak::{nunatak::Roles}::from_byte]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.from_byte (b : Std.U8) : Result (Option Roles) := do
  let i ← lift (UScalar.cast .Usize b)
  let dealer ← i / 3#usize
  let i1 ← lift (UScalar.cast .Usize b)
  let first ← i1 % 3#usize
  if dealer < 3#usize
  then
    if dealer != first
    then
      let i2 ← 3#usize - dealer
      let i3 ← i2 - first
      Roles.new dealer first i3
    else ok none
  else ok none

/-- [nunatak::{nunatak::Roles}::b]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.b (self : Roles) : Result Std.Usize := do
  ok self.first

/-- [nunatak::{nunatak::Roles}::a]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.a (self : Roles) : Result Std.Usize := do
  ok self.second

/-- [nunatak::{nunatak::Roles}::c]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.c (self : Roles) : Result Std.Usize := do
  ok self.dealer

/-- Trait implementation: [nunatak::{impl core::cmp::PartialEq<nunatak::Roles> for nunatak::Roles}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
impl_def Roles.Insts.CoreCmpPartialEqRoles : core.cmp.PartialEq Roles Roles
  := {
  eq := Roles.Insts.CoreCmpPartialEqRoles.eq
  ne := core.cmp.PartialEq.ne.trait_default Roles.Insts.CoreCmpPartialEqRoles
}

/-- [nunatak::{impl core::clone::Clone for nunatak::Abort}::clone]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [nunatak::{impl core::clone::Clone for nunatak::Abort}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::{impl core::marker::Copy for nunatak::Abort}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- [nunatak::{impl core::fmt::Debug for nunatak::Abort}::fmt]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | Abort.Malformed => core.fmt.Formatter.write_str f (Rust.toStr "Malformed")
  | Abort.Order => core.fmt.Formatter.write_str f (Rust.toStr "Order")
  | Abort.Mac => core.fmt.Formatter.write_str f (Rust.toStr "Mac")
  | Abort.Tag => core.fmt.Formatter.write_str f (Rust.toStr "Tag")
  | Abort.Proof => core.fmt.Formatter.write_str f (Rust.toStr "Proof")
  | Abort.Used => core.fmt.Formatter.write_str f (Rust.toStr "Used")
  | Abort.Verify => core.fmt.Formatter.write_str f (Rust.toStr "Verify")
  | Abort.Key => core.fmt.Formatter.write_str f (Rust.toStr "Key")

/-- Trait implementation: [nunatak::{impl core::fmt::Debug for nunatak::Abort}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [nunatak::{impl core::marker::StructuralPartialEq for nunatak::Abort}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [nunatak::{impl core::cmp::PartialEq<nunatak::Abort> for nunatak::Abort}::eq]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [nunatak::{impl core::cmp::PartialEq<nunatak::Abort> for nunatak::Abort}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [nunatak::{impl core::cmp::Eq for nunatak::Abort}::assert_fields_are_eq]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::{impl core::cmp::Eq for nunatak::Abort}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak::{impl core::clone::Clone for nunatak::Roles}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Roles.Insts.CoreCloneClone : core.clone.Clone Roles := {
  clone := Roles.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::{impl core::marker::Copy for nunatak::Roles}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Roles.Insts.CoreMarkerCopy : core.marker.Copy Roles := {
  cloneInst := Roles.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak::{impl core::marker::StructuralPartialEq for nunatak::Roles}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Roles.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Roles := {
}

/-- [nunatak::{impl core::cmp::Eq for nunatak::Roles}::assert_fields_are_eq]:
    Source: 'nunatak/src/lib.rs' -/
def _root_.nunatak.Roles.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Roles) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::{impl core::cmp::Eq for nunatak::Roles}]
    Source: 'nunatak/src/lib.rs' -/
@[reducible]
def _root_.nunatak.Roles.Insts.CoreCmpEq : core.cmp.Eq Roles := {
  partialEqInst := Roles.Insts.CoreCmpPartialEqRoles
  assert_fields_are_eq := Roles.Insts.CoreCmpEq.assert_fields_are_eq
}

end nunatak
