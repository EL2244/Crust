-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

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

/-- Trait implementation: [core::time::{impl core::cmp::Eq for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
def _root_.chain_relay.core.time.Duration.Insts.CoreCmpEq : core.cmp.Eq core.time.Duration := {
  partialEqInst := core.time.Duration.Insts.CoreCmpPartialEqDuration
  assert_fields_are_eq :=
    core.time.Duration.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [core::time::{impl core::cmp::PartialOrd<core::time::Duration> for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
impl_def core.time.Duration.Insts.CoreCmpPartialOrdDuration :
  core.cmp.PartialOrd core.time.Duration core.time.Duration := {
  partialEqInst := core.time.Duration.Insts.CoreCmpPartialEqDuration
  partial_cmp := core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp
  lt := core.cmp.PartialOrd.lt.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
  le := core.cmp.PartialOrd.le.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
  gt := core.cmp.PartialOrd.gt.trait_default
    core.time.Duration.Insts.CoreCmpPartialOrdDuration
}

/-- Trait implementation: [core::time::{impl core::cmp::Ord for core::time::Duration}]
    Source: 'core/src/time.rs' -/
@[reducible]
impl_def core.time.Duration.Insts.CoreCmpOrd : core.cmp.Ord core.time.Duration
  := {
  eqInst := core.time.Duration.Insts.CoreCmpEq
  partialOrdInst := core.time.Duration.Insts.CoreCmpPartialOrdDuration
  cmp := core.time.Duration.Insts.CoreCmpOrd.cmp
  max := core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd
  min := core.cmp.Ord.min.trait_default core.time.Duration.Insts.CoreCmpOrd
}

end chain_relay
