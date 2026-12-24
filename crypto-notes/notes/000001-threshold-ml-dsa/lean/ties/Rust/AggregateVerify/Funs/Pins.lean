-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Pins
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::pins::{impl core::clone::Clone for aggregate_verify::pins::SystemPin}::clone]:
    Source: 'aggregate/verify/src/pins.rs' -/
def _root_.aggregate_verify.pins.SystemPin.Insts.CoreCloneClone.clone
  (self : pins.SystemPin) : Result pins.SystemPin := do
  ok self

/-- Trait implementation: [aggregate_verify::pins::{impl core::clone::Clone for aggregate_verify::pins::SystemPin}]
    Source: 'aggregate/verify/src/pins.rs' -/
@[reducible]
def _root_.aggregate_verify.pins.SystemPin.Insts.CoreCloneClone : core.clone.Clone pins.SystemPin := {
  clone := pins.SystemPin.Insts.CoreCloneClone.clone
}

end aggregate_verify
