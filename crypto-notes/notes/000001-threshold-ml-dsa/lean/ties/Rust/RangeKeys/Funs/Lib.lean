-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::{impl core::clone::Clone for range_keys::Abort}::clone]:
    Source: 'range-keys/src/lib.rs' -/
def _root_.range_keys.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [range_keys::{impl core::clone::Clone for range_keys::Abort}]
    Source: 'range-keys/src/lib.rs' -/
@[reducible]
def _root_.range_keys.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [range_keys::{impl core::marker::Copy for range_keys::Abort}]
    Source: 'range-keys/src/lib.rs' -/
@[reducible]
def _root_.range_keys.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- [range_keys::{impl core::fmt::Debug for range_keys::Abort}::fmt::__OFFSET]
    Source: 'range-keys/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.DebugAbort.fmt.__OFFSET : Array Std.Usize 14#usize :=
  Array.make 14#usize [
    0#usize, 9#usize, 13#usize, 18#usize, 22#usize, 26#usize, 34#usize,
    41#usize, 47#usize, 52#usize, 55#usize, 62#usize, 68#usize, 73#usize
    ]

/-- [range_keys::{impl core::fmt::Debug for range_keys::Abort}::fmt::__NAMES]
    Source: 'range-keys/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.range_keys.DebugAbort.fmt.__NAMES : Str :=
  Rust.toStr
    "MalformedListTermsLifeJoinIdentityDealersQuorumIndexSumOpeningBudgetVouch"

/-- [range_keys::{impl core::fmt::Debug for range_keys::Abort}::fmt]:
    Source: 'range-keys/src/lib.rs' -/
def _root_.range_keys.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let self1 := read_discriminant self
  let __d ← lift (IScalar.hcast .Usize self1)
  let s ← lift (Array.to_slice DebugAbort.fmt.__OFFSET)
  core.fmt.Formatter.debug_c_like_enum_write_str f DebugAbort.fmt.__NAMES s __d

/-- Trait implementation: [range_keys::{impl core::fmt::Debug for range_keys::Abort}]
    Source: 'range-keys/src/lib.rs' -/
@[reducible]
def _root_.range_keys.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [range_keys::{impl core::marker::StructuralPartialEq for range_keys::Abort}]
    Source: 'range-keys/src/lib.rs' -/
@[reducible]
def _root_.range_keys.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [range_keys::{impl core::cmp::PartialEq<range_keys::Abort> for range_keys::Abort}::eq]:
    Source: 'range-keys/src/lib.rs' -/
def _root_.range_keys.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [range_keys::{impl core::cmp::PartialEq<range_keys::Abort> for range_keys::Abort}]
    Source: 'range-keys/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [range_keys::{impl core::cmp::Eq for range_keys::Abort}::assert_fields_are_eq]:
    Source: 'range-keys/src/lib.rs' -/
def _root_.range_keys.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [range_keys::{impl core::cmp::Eq for range_keys::Abort}]
    Source: 'range-keys/src/lib.rs' -/
@[reducible]
def _root_.range_keys.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

end range_keys
