-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::{impl core::convert::From<nunatak::Abort> for nunatak_stateless::Abort}::from]:
    Source: 'nunatak-stateless/src/lib.rs' -/
def _root_.nunatak_stateless.Abort.Insts.CoreConvertFromAbort.from
  (e : nunatak.Abort) : Result Abort := do
  match e with
  | nunatak.Abort.Malformed => ok Abort.Malformed
  | nunatak.Abort.Order => ok Abort.Malformed
  | nunatak.Abort.Mac => ok Abort.Malformed
  | nunatak.Abort.Tag => ok Abort.Malformed
  | nunatak.Abort.Proof => ok Abort.Proof
  | nunatak.Abort.Used => ok Abort.Malformed
  | nunatak.Abort.Verify => ok Abort.Malformed
  | nunatak.Abort.Key => ok Abort.Malformed

/-- Trait implementation: [nunatak_stateless::{impl core::convert::From<nunatak::Abort> for nunatak_stateless::Abort}]
    Source: 'nunatak-stateless/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless.Abort.Insts.CoreConvertFromAbort : core.convert.From Abort nunatak.Abort
  := {
  «from» := Abort.Insts.CoreConvertFromAbort.from
}

/-- [nunatak_stateless::{impl core::cmp::PartialEq<nunatak_stateless::Abort> for nunatak_stateless::Abort}::eq]:
    Source: 'nunatak-stateless/src/lib.rs' -/
def _root_.nunatak_stateless.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [nunatak_stateless::{impl core::clone::Clone for nunatak_stateless::Abort}::clone]:
    Source: 'nunatak-stateless/src/lib.rs' -/
def _root_.nunatak_stateless.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [nunatak_stateless::{impl core::clone::Clone for nunatak_stateless::Abort}]
    Source: 'nunatak-stateless/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak_stateless::{impl core::marker::Copy for nunatak_stateless::Abort}]
    Source: 'nunatak-stateless/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak_stateless::{impl core::marker::StructuralPartialEq for nunatak_stateless::Abort}]
    Source: 'nunatak-stateless/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- Trait implementation: [nunatak_stateless::{impl core::cmp::PartialEq<nunatak_stateless::Abort> for nunatak_stateless::Abort}]
    Source: 'nunatak-stateless/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [nunatak_stateless::{impl core::cmp::Eq for nunatak_stateless::Abort}::assert_fields_are_eq]:
    Source: 'nunatak-stateless/src/lib.rs' -/
def _root_.nunatak_stateless.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak_stateless::{impl core::cmp::Eq for nunatak_stateless::Abort}]
    Source: 'nunatak-stateless/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

end nunatak_stateless
