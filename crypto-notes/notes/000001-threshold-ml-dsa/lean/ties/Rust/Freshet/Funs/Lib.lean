-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::SALT_LEN]
    Source: 'freshet/src/lib.rs' -/
@[global_simps, irreducible] def SALT_LEN : Std.Usize := 48#usize

/-- [freshet::FINAL_LEN]
    Source: 'freshet/src/lib.rs' -/
@[global_simps, irreducible]
def FINAL_LEN : Result Std.Usize := SALT_LEN + nilas.suite.SIG_LEN

/-- [freshet::{impl core::clone::Clone for freshet::Abort}::clone]:
    Source: 'freshet/src/lib.rs' -/
def _root_.freshet.Abort.Insts.CoreCloneClone.clone (self : Abort) : Result Abort := do
  ok self

/-- Trait implementation: [freshet::{impl core::clone::Clone for freshet::Abort}]
    Source: 'freshet/src/lib.rs' -/
@[reducible]
def _root_.freshet.Abort.Insts.CoreCloneClone : core.clone.Clone Abort := {
  clone := Abort.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [freshet::{impl core::marker::Copy for freshet::Abort}]
    Source: 'freshet/src/lib.rs' -/
@[reducible]
def _root_.freshet.Abort.Insts.CoreMarkerCopy : core.marker.Copy Abort := {
  cloneInst := Abort.Insts.CoreCloneClone
}

/-- [freshet::{impl core::fmt::Debug for freshet::Abort}::fmt::__OFFSET]
    Source: 'freshet/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.freshet.DebugAbort.fmt.__OFFSET : Array Std.Usize 14#usize :=
  Array.make 14#usize [
    0#usize, 9#usize, 16#usize, 21#usize, 25#usize, 31#usize, 38#usize,
    43#usize, 52#usize, 59#usize, 66#usize, 72#usize, 79#usize, 86#usize
    ]

/-- [freshet::{impl core::fmt::Debug for freshet::Abort}::fmt::__NAMES]
    Source: 'freshet/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.freshet.DebugAbort.fmt.__NAMES : Str :=
  Rust.toStr
    "MalformedMembersTableViewNoncesMessageVotedSignatureSessionDealersQuorumOpeningColumns"

/-- [freshet::{impl core::fmt::Debug for freshet::Abort}::fmt]:
    Source: 'freshet/src/lib.rs' -/
def _root_.freshet.Abort.Insts.CoreFmtDebug.fmt
  (self : Abort) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let self1 := read_discriminant self
  let __d ← lift (IScalar.hcast .Usize self1)
  let s ← lift (Array.to_slice DebugAbort.fmt.__OFFSET)
  core.fmt.Formatter.debug_c_like_enum_write_str f DebugAbort.fmt.__NAMES s __d

/-- Trait implementation: [freshet::{impl core::fmt::Debug for freshet::Abort}]
    Source: 'freshet/src/lib.rs' -/
@[reducible]
def _root_.freshet.Abort.Insts.CoreFmtDebug : core.fmt.Debug Abort := {
  fmt := Abort.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [freshet::{impl core::marker::StructuralPartialEq for freshet::Abort}]
    Source: 'freshet/src/lib.rs' -/
@[reducible]
def _root_.freshet.Abort.Insts.CoreMarkerStructuralPartialEq : core.marker.StructuralPartialEq
  Abort := {
}

/-- [freshet::{impl core::cmp::PartialEq<freshet::Abort> for freshet::Abort}::eq]:
    Source: 'freshet/src/lib.rs' -/
def _root_.freshet.Abort.Insts.CoreCmpPartialEqAbort.eq
  (self : Abort) (other : Abort) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [freshet::{impl core::cmp::PartialEq<freshet::Abort> for freshet::Abort}]
    Source: 'freshet/src/lib.rs' -/
@[reducible]
impl_def Abort.Insts.CoreCmpPartialEqAbort : core.cmp.PartialEq Abort Abort
  := {
  eq := Abort.Insts.CoreCmpPartialEqAbort.eq
  ne := core.cmp.PartialEq.ne.trait_default Abort.Insts.CoreCmpPartialEqAbort
}

/-- [freshet::{impl core::cmp::Eq for freshet::Abort}::assert_fields_are_eq]:
    Source: 'freshet/src/lib.rs' -/
def _root_.freshet.Abort.Insts.CoreCmpEq.assert_fields_are_eq
  (self : Abort) : Result Unit := do
  ok ()

/-- Trait implementation: [freshet::{impl core::cmp::Eq for freshet::Abort}]
    Source: 'freshet/src/lib.rs' -/
@[reducible]
def _root_.freshet.Abort.Insts.CoreCmpEq : core.cmp.Eq Abort := {
  partialEqInst := Abort.Insts.CoreCmpPartialEqAbort
  assert_fields_are_eq := Abort.Insts.CoreCmpEq.assert_fields_are_eq
}

end freshet
