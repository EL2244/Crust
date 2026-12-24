-- Written by code/translate.sh from the crate glaze-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeKeygen.Types
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_keygen

variable [X : pingo.Keys]

/-- [glaze::params::{impl core::clone::Clone for glaze::params::Row}::clone]:
    Source: 'glaze/core/src/params.rs' -/
def _root_.glaze_keygen.glaze.params.Row.Insts.CoreCloneClone.clone
  (self : glaze.params.Row) : Result glaze.params.Row := do
  ok self

/-- Trait implementation: [glaze::params::{impl core::clone::Clone for glaze::params::Row}]
    Source: 'glaze/core/src/params.rs' -/
@[reducible]
def _root_.glaze_keygen.glaze.params.Row.Insts.CoreCloneClone : core.clone.Clone glaze.params.Row
  := {
  clone := glaze.params.Row.Insts.CoreCloneClone.clone
}

end glaze_keygen
