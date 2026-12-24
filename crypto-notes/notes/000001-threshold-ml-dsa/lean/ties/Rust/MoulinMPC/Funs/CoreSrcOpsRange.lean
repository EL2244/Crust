-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.Std.Extra.Range
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- Trait implementation: [core::ops::range::{impl core::clone::Clone for core::ops::range::Range<Idx>}]
    Source: 'core/src/ops/range.rs' -/
@[reducible]
def _root_.moulin_mpc.core.ops.range.Range.Insts.CoreCloneClone {Idx : Type} (cloneCloneInst :
  core.clone.Clone Idx) : core.clone.Clone (core.ops.range.Range Idx) := {
  clone := core.ops.range.Range.Insts.CoreCloneClone.clone cloneCloneInst
}

end moulin_mpc
