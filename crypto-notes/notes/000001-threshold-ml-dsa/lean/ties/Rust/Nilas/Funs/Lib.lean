-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
import Rust.Nilas.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

variable [X : Ext]

/-- [nilas::{impl core::fmt::Debug for nilas::Abort}::fmt::__OFFSET]
    Source: 'nilas/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.nilas.DebugAbort.fmt.__OFFSET : Array Std.Usize 12#usize :=
  Array.make 12#usize [
    0#usize, 9#usize, 13#usize, 22#usize, 27#usize, 39#usize, 52#usize,
    59#usize, 67#usize, 72#usize, 78#usize, 86#usize
    ]

/-- [nilas::{impl core::fmt::Debug for nilas::Abort}::fmt::__NAMES]
    Source: 'nilas/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.nilas.DebugAbort.fmt.__NAMES : Str :=
  Rust.toStr
    "MalformedListSignerSetTermsDisagreementOwnCommitmentOpeningIdentityVouchBudgetResponse"

/-- [nilas::{impl core::fmt::Debug for nilas::Abort}::fmt]:
    Source: 'nilas/src/lib.rs' -/
def _root_.nilas.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let self1 := read_discriminant self
  let __d ← lift (IScalar.hcast .Usize self1)
  let s ← lift (Array.to_slice DebugAbort.fmt.__OFFSET)
  core.fmt.Formatter.debug_c_like_enum_write_str f DebugAbort.fmt.__NAMES s __d

/-- Trait implementation: [nilas::{impl core::fmt::Debug for nilas::Abort}]
    Source: 'nilas/src/lib.rs' -/
@[reducible]
def _root_.nilas.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

/-- [nilas::{impl core::cmp::PartialEq<nilas::Abort> for nilas::Abort}::eq]:
    Source: 'nilas/src/lib.rs' -/
def _root_.nilas.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [nilas::{impl core::clone::Clone for nilas::Abort}::clone]:
    Source: 'nilas/src/lib.rs' -/
def _root_.nilas.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [nilas::{impl core::clone::Clone for nilas::Abort}]
    Source: 'nilas/src/lib.rs' -/
@[reducible]
def _root_.nilas.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nilas::{impl core::marker::Copy for nilas::Abort}]
    Source: 'nilas/src/lib.rs' -/
@[reducible]
def _root_.nilas.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- Trait implementation: [nilas::{impl core::marker::StructuralPartialEq for nilas::Abort}]
    Source: 'nilas/src/lib.rs' -/
@[reducible]
def _root_.nilas.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- Trait implementation: [nilas::{impl core::cmp::PartialEq<nilas::Abort> for nilas::Abort}]
    Source: 'nilas/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [nilas::{impl core::cmp::Eq for nilas::Abort}::assert_fields_are_eq]:
    Source: 'nilas/src/lib.rs' -/
def _root_.nilas.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [nilas::{impl core::cmp::Eq for nilas::Abort}]
    Source: 'nilas/src/lib.rs' -/
@[reducible]
def _root_.nilas.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

end nilas
