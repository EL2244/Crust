-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- Trait implementation: [core::time::{impl core::cmp::PartialEq<core::time::Duration> for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
impl_def core.time.Duration.Insts.CoreCmpPartialEqDuration : core.cmp.PartialEq
  core.time.Duration core.time.Duration := {
  eq := core.time.Duration.Insts.CoreCmpPartialEqDuration.eq
  ne := core.cmp.PartialEq.ne.trait_default
    core.time.Duration.Insts.CoreCmpPartialEqDuration
}

/-- Trait implementation: [core::time::{impl core::cmp::PartialOrd<core::time::Duration> for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
impl_def core.time.Duration.Insts.CoreCmpPartialOrdDuration :
  core.cmp.PartialOrd core.time.Duration core.time.Duration := {
  partialEqInst := core.time.Duration.Insts.CoreCmpPartialEqDuration
  partial_cmp := core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp
  le := core.cmp.PartialOrd.le.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
}

end chain_locked
