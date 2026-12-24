-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoBound.Funs.Key
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::key::bound::{impl core::clone::Clone for pingo::key::bound::Form}::clone]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Form.Insts.CoreCloneClone.clone
  (self : key.bound.Form) : Result key.bound.Form := do
  ok self

/-- Trait implementation: [pingo::key::bound::{impl core::clone::Clone for pingo::key::bound::Form}]
    Source: 'glaze/shared/src/key/bound.rs' -/
@[reducible]
def _root_.pingo.key.bound.Form.Insts.CoreCloneClone : core.clone.Clone key.bound.Form := {
  clone := key.bound.Form.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::key::bound::{impl core::marker::Copy for pingo::key::bound::Form}]
    Source: 'glaze/shared/src/key/bound.rs' -/
@[reducible]
def _root_.pingo.key.bound.Form.Insts.CoreMarkerCopy : core.marker.Copy key.bound.Form := {
  cloneInst := key.bound.Form.Insts.CoreCloneClone
}

/-- Trait implementation: [pingo::key::bound::{impl core::marker::StructuralPartialEq for pingo::key::bound::Form}]
    Source: 'glaze/shared/src/key/bound.rs' -/
@[reducible]
def _root_.pingo.key.bound.Form.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq key.bound.Form := {
}

/-- [pingo::key::bound::{impl core::cmp::PartialEq<pingo::key::bound::Form> for pingo::key::bound::Form}::eq]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Form.Insts.CoreCmpPartialEqForm.eq
  (self : key.bound.Form) (other : key.bound.Form) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [pingo::key::bound::{impl core::cmp::PartialEq<pingo::key::bound::Form> for pingo::key::bound::Form}]
    Source: 'glaze/shared/src/key/bound.rs' -/
@[reducible]
impl_def key.bound.Form.Insts.CoreCmpPartialEqForm : core.cmp.PartialEq
  key.bound.Form key.bound.Form := {
  eq := key.bound.Form.Insts.CoreCmpPartialEqForm.eq
  ne := core.cmp.PartialEq.ne.trait_default
    key.bound.Form.Insts.CoreCmpPartialEqForm
}

/-- [pingo::key::bound::{impl core::cmp::Eq for pingo::key::bound::Form}::assert_fields_are_eq]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Form.Insts.CoreCmpEq.assert_fields_are_eq
  (self : key.bound.Form) : Result Unit := do
  ok ()

/-- Trait implementation: [pingo::key::bound::{impl core::cmp::Eq for pingo::key::bound::Form}]
    Source: 'glaze/shared/src/key/bound.rs' -/
@[reducible]
def _root_.pingo.key.bound.Form.Insts.CoreCmpEq : core.cmp.Eq key.bound.Form := {
  partialEqInst := key.bound.Form.Insts.CoreCmpPartialEqForm
  assert_fields_are_eq := key.bound.Form.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [pingo::key::bound::{pingo::key::bound::Form}::byte]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Form.byte (self : key.bound.Form) : Result Std.U8 := do
  match self with
  | key.bound.Form.Bound => ok 2#u8
  | key.bound.Form.Late => ok 3#u8

/-- [pingo::key::bound::{pingo::key::bound::Form}::of]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Form.of (byte : Std.U8) : Result (Option key.bound.Form) := do
  match byte with
  | 2#uscalar => ok (some key.bound.Form.Bound)
  | 3#uscalar => ok (some key.bound.Form.Late)
  | _ => ok none

/-- [pingo::key::bound::{impl core::clone::Clone for pingo::key::bound::Group}::clone]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Group.Insts.CoreCloneClone.clone
  (self : key.bound.Group) : Result key.bound.Group := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.inner
  let f ← key.bound.Form.Insts.CoreCloneClone.clone self.form
  ok { inner := a, form := f }

/-- Trait implementation: [pingo::key::bound::{impl core::clone::Clone for pingo::key::bound::Group}]
    Source: 'glaze/shared/src/key/bound.rs' -/
@[reducible]
def _root_.pingo.key.bound.Group.Insts.CoreCloneClone : core.clone.Clone key.bound.Group
  := {
  clone := key.bound.Group.Insts.CoreCloneClone.clone
}

/-- [pingo::key::bound::{pingo::key::bound::Group}::values]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Group.values
  (self : key.bound.Group) : Result (alloc.sync.Arc key.Group) := do
  ok self.inner

/-- [pingo::key::bound::{pingo::key::bound::Group}::form]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Group.impl.form
  (self : key.bound.Group) : Result key.bound.Form := do
  ok self.form

/-- [pingo::key::bound::{pingo::key::bound::Group}::kid]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Group.kid
  (self : key.bound.Group) : Result (Array Std.U8 64#usize) := do
  let g ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.inner
  ok g.kid

/-- [pingo::key::bound::{pingo::key::bound::Store}::group]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Store.group
  (self : key.bound.Store) : Result key.bound.Group := do
  let a ← key.Store.impl.group self.inner
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  ok { inner := a1, form := self.form }

/-- [pingo::key::bound::{pingo::key::bound::Store}::party]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Store.party (self : key.bound.Store) : Result Std.Usize := do
  key.Store.impl.party self.inner

/-- [pingo::key::bound::{pingo::key::bound::Store}::key]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Store.key
  (self : key.bound.Store) (set : Slice Std.Usize) :
  Result (core.result.Result key.bound.Key Abort)
  := do
  let r ← key.Store.key self.inner set
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← alloc.sync.Arc.new val
    ok (core.result.Result.Ok
      { inner := a, form := self.form, build := self.build })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.bound.Key (core.convert.FromSame Abort) residual

/-- [pingo::key::bound::{impl core::clone::Clone for pingo::key::bound::Key}::clone]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Key.Insts.CoreCloneClone.clone
  (self : key.bound.Key) : Result key.bound.Key := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.inner
  let f ← key.bound.Form.Insts.CoreCloneClone.clone self.form
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.build
  ok { inner := a, form := f, build := a1 }

/-- Trait implementation: [pingo::key::bound::{impl core::clone::Clone for pingo::key::bound::Key}]
    Source: 'glaze/shared/src/key/bound.rs' -/
@[reducible]
def _root_.pingo.key.bound.Key.Insts.CoreCloneClone : core.clone.Clone key.bound.Key := {
  clone := key.bound.Key.Insts.CoreCloneClone.clone
}

/-- [pingo::key::bound::{pingo::key::bound::Key}::group]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Key.group (self : key.bound.Key) : Result key.bound.Group := do
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.inner
  let a ← key.Key.impl.group k
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  ok { inner := a1, form := self.form }

/-- [pingo::key::bound::{pingo::key::bound::Key}::form]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Key.impl.form
  (self : key.bound.Key) : Result key.bound.Form := do
  ok self.form

/-- [pingo::key::bound::{pingo::key::bound::Key}::set]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Key.set (self : key.bound.Key) : Result (Slice Std.Usize) := do
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.inner
  key.Key.impl.set k

/-- [pingo::key::bound::{pingo::key::bound::Key}::place]:
    Source: 'glaze/shared/src/key/bound.rs' -/
def _root_.pingo.key.bound.Key.place (self : key.bound.Key) : Result Std.Usize := do
  let k ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.inner
  key.Key.impl.place k

end pingo
