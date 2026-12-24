-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- Trait implementation: [core::option::{impl core::clone::Clone for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.aggregate_verify.core.option.Option.Insts.CoreCloneClone {T : Type} (cloneCloneInst :
  core.clone.Clone T) : core.clone.Clone (Option T) := {
  clone := core.option.Option.Insts.CoreCloneClone.clone cloneCloneInst
}

end aggregate_verify
