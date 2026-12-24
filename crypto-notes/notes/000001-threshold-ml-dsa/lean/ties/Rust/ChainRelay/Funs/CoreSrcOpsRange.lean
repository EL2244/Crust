-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
import Rust.Std.Extra.Bounds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

variable [X : Ext]

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeFrom<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_relay.core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.RangeFrom T) T := {
  start_bound :=
    core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::RangeTo<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_relay.core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.RangeTo T) T := {
  start_bound :=
    core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds.end_bound
}

/-- Trait implementation: [core::ops::range::{impl core::ops::range::RangeBounds<T> for core::ops::range::Range<T>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.chain_relay.core.ops.range.Range.Insts.CoreOpsRangeRangeBounds (T : Type) :
  core.ops.range.RangeBounds (core.ops.range.Range T) T := {
  start_bound := core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.start_bound
  end_bound := core.ops.range.Range.Insts.CoreOpsRangeRangeBounds.end_bound
}

end chain_relay
