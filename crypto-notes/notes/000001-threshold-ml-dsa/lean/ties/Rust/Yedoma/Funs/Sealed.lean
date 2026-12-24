-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::sealed::{impl core::cmp::PartialEq<yedoma::sealed::Seals> for yedoma::sealed::Seals}::eq]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Seals.Insts.CoreCmpPartialEqSeals.eq
  (self : sealed.Seals) (other : sealed.Seals) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [yedoma::sealed::{impl core::cmp::PartialEq<yedoma::sealed::Seals> for yedoma::sealed::Seals}]
    Source: 'yedoma/src/sealed.rs' -/
@[reducible]
impl_def sealed.Seals.Insts.CoreCmpPartialEqSeals : core.cmp.PartialEq
  sealed.Seals sealed.Seals := {
  eq := sealed.Seals.Insts.CoreCmpPartialEqSeals.eq
  ne := core.cmp.PartialEq.ne.trait_default
    sealed.Seals.Insts.CoreCmpPartialEqSeals
}

/-- [yedoma::sealed::{yedoma::profile::Profile}::sealed]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Profile.sealed (self : profile.Profile) : Result Bool := do
  core.cmp.PartialEq.ne.trait_default sealed.Seals.Insts.CoreCmpPartialEqSeals
    self.seals sealed.Seals.None

/-- [yedoma::sealed::{yedoma::profile::Profile}::seals_fit]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Profile.seals_fit (self : profile.Profile) : Result Bool := do
  let b ← sealed.Profile.sealed self
  if b
  then
    if self.approval
    then ok false
    else
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          sealed.Seals.Insts.CoreCmpPartialEqSeals self.seals sealed.Seals.Lean
      if b1
      then ok true
      else ok (self.slots > 1#usize)
  else
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        sealed.Seals.Insts.CoreCmpPartialEqSeals self.seals sealed.Seals.Lean
    if b1
    then ok true
    else ok (self.slots > 1#usize)

/-- [yedoma::sealed::{yedoma::sealed::Seals}::of]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Seals.of (flags : Std.U8) : Result sealed.Seals := do
  match flags with
  | 1#uscalar => ok sealed.Seals.All
  | 3#uscalar => ok sealed.Seals.Lean
  | _ => ok sealed.Seals.None

/-- [yedoma::sealed::SEAL_LOW]
    Source: 'yedoma/src/sealed.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.sealed.SEAL_LOW : Result Std.U64 := 1#u64 <<< 13#i32

/-- [yedoma::sealed::{impl core::clone::Clone for yedoma::sealed::Seals}::clone]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Seals.Insts.CoreCloneClone.clone
  (self : sealed.Seals) : Result sealed.Seals := do
  ok self

/-- Trait implementation: [yedoma::sealed::{impl core::clone::Clone for yedoma::sealed::Seals}]
    Source: 'yedoma/src/sealed.rs' -/
@[reducible]
def _root_.yedoma.sealed.Seals.Insts.CoreCloneClone : core.clone.Clone sealed.Seals := {
  clone := sealed.Seals.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::sealed::{impl core::marker::Copy for yedoma::sealed::Seals}]
    Source: 'yedoma/src/sealed.rs' -/
@[reducible]
def _root_.yedoma.sealed.Seals.Insts.CoreMarkerCopy : core.marker.Copy sealed.Seals := {
  cloneInst := sealed.Seals.Insts.CoreCloneClone
}

/-- Trait implementation: [yedoma::sealed::{impl core::marker::StructuralPartialEq for yedoma::sealed::Seals}]
    Source: 'yedoma/src/sealed.rs' -/
@[reducible]
def _root_.yedoma.sealed.Seals.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq sealed.Seals := {
}

/-- [yedoma::sealed::{impl core::cmp::Eq for yedoma::sealed::Seals}::assert_fields_are_eq]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Seals.Insts.CoreCmpEq.assert_fields_are_eq
  (self : sealed.Seals) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::sealed::{impl core::cmp::Eq for yedoma::sealed::Seals}]
    Source: 'yedoma/src/sealed.rs' -/
@[reducible]
def _root_.yedoma.sealed.Seals.Insts.CoreCmpEq : core.cmp.Eq sealed.Seals := {
  partialEqInst := sealed.Seals.Insts.CoreCmpPartialEqSeals
  assert_fields_are_eq := sealed.Seals.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::sealed::{yedoma::profile::Profile}::under]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Profile.under
  (self : profile.Profile) (seals : sealed.Seals) :
  Result profile.Profile
  := do
  ok { self with approval := false, seals }

/-- [yedoma::sealed::{yedoma::profile::Profile}::guarded]:
    Source: 'yedoma/src/sealed.rs' -/
def _root_.yedoma.sealed.Profile.guarded
  (self : profile.Profile) (parties : seed_engine.program.Parties)
  (guards : Std.U32) :
  Result seed_engine.program.Parties
  := do
  let b ← sealed.Profile.sealed self
  if b
  then ok { parties with narrow := guards }
  else ok parties

end yedoma
