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

/-- [ogive::switch::kept]:
    Source: 'ogive/src/switch.rs' -/
def _root_.ogive.switch.kept (r : switch.Rule) : Result Bool := do
  ok true

/-- [ogive::switch::cheat]:
    Source: 'ogive/src/switch.rs' -/
def _root_.ogive.switch.cheat
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (s : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  ok s

/-- [ogive::switch::{impl core::clone::Clone for ogive::switch::Rule}::clone]:
    Source: 'ogive/src/switch.rs' -/
def _root_.ogive.switch.Rule.Insts.CoreCloneClone.clone
  (self : switch.Rule) : Result switch.Rule := do
  ok self

/-- Trait implementation: [ogive::switch::{impl core::clone::Clone for ogive::switch::Rule}]
    Source: 'ogive/src/switch.rs' -/
@[reducible]
def _root_.ogive.switch.Rule.Insts.CoreCloneClone : core.clone.Clone switch.Rule := {
  clone := switch.Rule.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [ogive::switch::{impl core::marker::Copy for ogive::switch::Rule}]
    Source: 'ogive/src/switch.rs' -/
@[reducible]
def _root_.ogive.switch.Rule.Insts.CoreMarkerCopy : core.marker.Copy switch.Rule := {
  cloneInst := switch.Rule.Insts.CoreCloneClone
}

/-- Trait implementation: [ogive::switch::{impl core::marker::StructuralPartialEq for ogive::switch::Rule}]
    Source: 'ogive/src/switch.rs' -/
@[reducible]
def _root_.ogive.switch.Rule.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq switch.Rule := {
}

/-- [ogive::switch::{impl core::cmp::PartialEq<ogive::switch::Rule> for ogive::switch::Rule}::eq]:
    Source: 'ogive/src/switch.rs' -/
def _root_.ogive.switch.Rule.Insts.CoreCmpPartialEqRule.eq
  (self : switch.Rule) (other : switch.Rule) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [ogive::switch::{impl core::cmp::PartialEq<ogive::switch::Rule> for ogive::switch::Rule}]
    Source: 'ogive/src/switch.rs' -/
@[reducible]
impl_def switch.Rule.Insts.CoreCmpPartialEqRule : core.cmp.PartialEq
  switch.Rule switch.Rule := {
  eq := switch.Rule.Insts.CoreCmpPartialEqRule.eq
  ne := core.cmp.PartialEq.ne.trait_default
    switch.Rule.Insts.CoreCmpPartialEqRule
}

/-- [ogive::switch::{impl core::cmp::Eq for ogive::switch::Rule}::assert_fields_are_eq]:
    Source: 'ogive/src/switch.rs' -/
def _root_.ogive.switch.Rule.Insts.CoreCmpEq.assert_fields_are_eq
  (self : switch.Rule) : Result Unit := do
  ok ()

/-- Trait implementation: [ogive::switch::{impl core::cmp::Eq for ogive::switch::Rule}]
    Source: 'ogive/src/switch.rs' -/
@[reducible]
def _root_.ogive.switch.Rule.Insts.CoreCmpEq : core.cmp.Eq switch.Rule := {
  partialEqInst := switch.Rule.Insts.CoreCmpPartialEqRule
  assert_fields_are_eq := switch.Rule.Insts.CoreCmpEq.assert_fields_are_eq
}

end ogive
