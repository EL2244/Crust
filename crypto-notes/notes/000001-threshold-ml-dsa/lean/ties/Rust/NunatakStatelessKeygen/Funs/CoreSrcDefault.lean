-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- Trait implementation: [core::default::{impl core::default::Default for bool}]
    Source: 'core/src/default.rs' -/
@[reducible]
def _root_.nunatak_stateless.Bool.Insts.CoreDefaultDefault : core.default.Default Bool := {
  default := core.default.DefaultBool.default
}

end nunatak_stateless
