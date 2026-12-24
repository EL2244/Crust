-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::of]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.of
  (D : Std.Usize) (x : Std.U32) : Result (extension.Ext D) := do
  let out := Array.repeat D 0#u32
  let out1 ← Array.update out 0#usize x
  ok out1

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::is_base]: loop body 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.extension.Ext.is_base_loop.body
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext D) (base : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext D) ×
    Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done base)
  | some i =>
    let i1 ← Array.index_usize self i
    if i1 != 0#u32
    then ok (cont (iter1, self, false))
    else ok (cont (iter1, self, base))

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::is_base]: loop 0:
    Source: 'gyre-helped/src/extension.rs' -/
@[rust_loop]
def _root_.gyre_helped.extension.Ext.is_base_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext D) (base : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, self1, base1) => extension.Ext.is_base_loop.body iter1 self1
      base1)
    (iter, self, base)

/-- [gyre_helped::extension::{gyre_helped::extension::Ext<D>}::is_base]:
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.is_base
  {D : Std.Usize} (self : extension.Ext D) : Result Bool := do
  extension.Ext.is_base_loop { start := 1#usize, «end» := D } self true

/-- [gyre_helped::extension::{impl core::cmp::PartialEq<gyre_helped::extension::Ext<D>> for gyre_helped::extension::Ext<D>}::eq]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.Insts.CoreCmpPartialEqExt.eq
  {D : Std.Usize} (self : extension.Ext D) (other : extension.Ext D) :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self other

/-- Trait implementation: [gyre_helped::extension::{impl core::cmp::PartialEq<gyre_helped::extension::Ext<D>> for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
impl_def extension.Ext.Insts.CoreCmpPartialEqExt (D : Std.Usize) :
  core.cmp.PartialEq (extension.Ext D) (extension.Ext D) := {
  eq := extension.Ext.Insts.CoreCmpPartialEqExt.eq
  ne := core.cmp.PartialEq.ne.trait_default
    (extension.Ext.Insts.CoreCmpPartialEqExt D)
}

/-- Trait implementation: [gyre_helped::extension::{impl core::marker::StructuralPartialEq for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.Insts.CoreMarkerStructuralPartialEq (D : Std.Usize) :
  core.marker.StructuralPartialEq (extension.Ext D) := {
}

/-- [gyre_helped::extension::{impl core::cmp::Eq for gyre_helped::extension::Ext<D>}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.Insts.CoreCmpEq.assert_fields_are_eq
  {D : Std.Usize} (self : extension.Ext D) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::extension::{impl core::cmp::Eq for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.Insts.CoreCmpEq (D : Std.Usize) : core.cmp.Eq (extension.Ext
  D) := {
  partialEqInst := extension.Ext.Insts.CoreCmpPartialEqExt D
  assert_fields_are_eq := extension.Ext.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::extension::{impl core::fmt::Debug for gyre_helped::extension::Ext<D>}::fmt]:
    Source: 'gyre-helped/src/extension.rs' -/
def _root_.gyre_helped.extension.Ext.Insts.CoreFmtDebug.fmt
  {D : Std.Usize} (self : extension.Ext D) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  let dyn :=
    Dyn.mk _ (core.fmt.DebugShared (Array.Insts.CoreFmtDebug D
      core.fmt.DebugU32)) self
  core.fmt.Formatter.debug_tuple_field1_finish f (Rust.toStr "Ext") dyn

/-- Trait implementation: [gyre_helped::extension::{impl core::fmt::Debug for gyre_helped::extension::Ext<D>}]
    Source: 'gyre-helped/src/extension.rs' -/
@[reducible]
def _root_.gyre_helped.extension.Ext.Insts.CoreFmtDebug (D : Std.Usize) : core.fmt.Debug
  (extension.Ext D) := {
  fmt := extension.Ext.Insts.CoreFmtDebug.fmt
}

end gyre_helped
