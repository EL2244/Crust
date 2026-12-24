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

/-- Trait implementation: [core::option::{impl core::clone::Clone for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.gyre.core.option.Option.Insts.CoreCloneClone {T : Type} (cloneCloneInst :
  core.clone.Clone T) : core.clone.Clone (Option T) := {
  clone := core.option.Option.Insts.CoreCloneClone.clone cloneCloneInst
}

/-- Trait implementation: [core::option::{impl core::default::Default for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.gyre.core.option.Option.Insts.CoreDefaultDefault (T : Type) :
  core.default.Default (Option T) := {
  default := core.option.Option.Insts.CoreDefaultDefault.default T
}

/-- Trait implementation: [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
impl_def core.option.Option.Insts.CoreCmpPartialEqOption {T : Type}
  (cmpPartialEqInst : core.cmp.PartialEq T T) : core.cmp.PartialEq (Option T)
  (Option T) := {
  eq := core.option.Option.Insts.CoreCmpPartialEqOption.eq cmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default
    (core.option.Option.Insts.CoreCmpPartialEqOption cmpPartialEqInst)
}

end gyre
