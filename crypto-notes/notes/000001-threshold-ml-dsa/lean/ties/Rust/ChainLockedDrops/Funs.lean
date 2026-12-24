-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLockedDrops.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : chain_locked.Ext]

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{impl core::ops::function::Fn<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{closure}}::call]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
  (c : prepare.wire.Pipe.drop_run.closure) (tupled_args : prepare.wire.Head) :
  Result Bool
  := do
  ok (tupled_args.kind >= prepare.wire.CARD)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{impl core::ops::function::FnMut<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{closure}}::call_mut]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
  (state : prepare.wire.Pipe.drop_run.closure) (args : prepare.wire.Head) :
  Result (Bool × prepare.wire.Pipe.drop_run.closure)
  := do
  let b ←
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
      state args
  ok (b, state)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{impl core::ops::function::FnOnce<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{closure}}::call_once]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool.call_once
  (c : prepare.wire.Pipe.drop_run.closure) (h : prepare.wire.Head) :
  Result Bool
  := do
  let (b, _) ←
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
      c h
  ok b

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{impl core::ops::function::FnOnce<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool
  : core.ops.function.FnOnce prepare.wire.Pipe.drop_run.closure
  prepare.wire.Head Bool := {
  call_once :=
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool.call_once
}

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{impl core::ops::function::FnMut<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool
  : core.ops.function.FnMut prepare.wire.Pipe.drop_run.closure
  prepare.wire.Head Bool := {
  FnOnceInst :=
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool
  call_mut :=
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
}

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{impl core::ops::function::Fn<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool
  : core.ops.function.Fn prepare.wire.Pipe.drop_run.closure prepare.wire.Head
  Bool := {
  FnMutInst :=
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool
  call :=
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
}

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_run
  (self : prepare.wire.Pipe) : Result prepare.wire.Pipe := do
  prepare.wire.Pipe.retain
    prepare.wire.Pipe.drop_run.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool
    self ()

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{impl core::ops::function::Fn<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{closure}}::call]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
  (c : prepare.wire.Pipe.drop_calls.closure) (tupled_args : prepare.wire.Head)
  :
  Result Bool
  := do
  ok (tupled_args.kind != prepare.wire.RETIRE)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{impl core::ops::function::FnMut<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{closure}}::call_mut]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
  (state : prepare.wire.Pipe.drop_calls.closure) (args : prepare.wire.Head) :
  Result (Bool × prepare.wire.Pipe.drop_calls.closure)
  := do
  let b ←
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
      state args
  ok (b, state)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{impl core::ops::function::FnOnce<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{closure}}::call_once]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool.call_once
  (c : prepare.wire.Pipe.drop_calls.closure) (h : prepare.wire.Head) :
  Result Bool
  := do
  let (b, _) ←
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
      c h
  ok b

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{impl core::ops::function::FnOnce<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool
  : core.ops.function.FnOnce prepare.wire.Pipe.drop_calls.closure
  prepare.wire.Head Bool := {
  call_once :=
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool.call_once
}

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{impl core::ops::function::FnMut<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool
  : core.ops.function.FnMut prepare.wire.Pipe.drop_calls.closure
  prepare.wire.Head Bool := {
  FnOnceInst :=
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool
  call_mut :=
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
}

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{impl core::ops::function::Fn<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool
  : core.ops.function.Fn prepare.wire.Pipe.drop_calls.closure prepare.wire.Head
  Bool := {
  FnMutInst :=
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool
  call :=
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
}

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.drop_calls
  (self : prepare.wire.Pipe) : Result prepare.wire.Pipe := do
  prepare.wire.Pipe.retain
    prepare.wire.Pipe.drop_calls.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool
    self ()

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{impl core::ops::function::Fn<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{closure}}::call]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
  (c : prepare.wire.Pipe.clear.closure) (tupled_args : prepare.wire.Head) :
  Result Bool
  := do
  ok false

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{impl core::ops::function::FnMut<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{closure}}::call_mut]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
  (state : prepare.wire.Pipe.clear.closure) (args : prepare.wire.Head) :
  Result (Bool × prepare.wire.Pipe.clear.closure)
  := do
  let b ←
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
      state args
  ok (b, state)

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{impl core::ops::function::FnOnce<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{closure}}::call_once]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool.call_once
  (c : prepare.wire.Pipe.clear.closure) (h : prepare.wire.Head) :
  Result Bool
  := do
  let (b, _) ←
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
      c h
  ok b

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{impl core::ops::function::FnOnce<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool
  : core.ops.function.FnOnce prepare.wire.Pipe.clear.closure prepare.wire.Head
  Bool := {
  call_once :=
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool.call_once
}

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{impl core::ops::function::FnMut<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool
  : core.ops.function.FnMut prepare.wire.Pipe.clear.closure prepare.wire.Head
  Bool := {
  FnOnceInst :=
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedHeadBool
  call_mut :=
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool.call_mut
}

/-- Trait implementation: [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{impl core::ops::function::Fn<(&'_ chain_locked::prepare::wire::Head,), bool> for chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{closure}}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool
  : core.ops.function.Fn prepare.wire.Pipe.clear.closure prepare.wire.Head Bool
  := {
  FnMutInst :=
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnMutTupleSharedHeadBool
  call :=
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool.call
}

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear]:
    Source: 'locked/src/prepare/wire.rs' -/
def _root_.chain_locked.prepare.wire.Pipe.clear
  (self : prepare.wire.Pipe) : Result prepare.wire.Pipe := do
  prepare.wire.Pipe.retain
    prepare.wire.Pipe.clear.closure.Insts.CoreOpsFunctionFnTupleSharedHeadBool
    self ()

end chain_locked
