-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [core::default::{impl core::default::Default for bool}]
    Source: 'core/src/default.rs' -/
@[reducible]
def _root_.moulin_majority_full.Bool.Insts.CoreDefaultDefault : core.default.Default Bool := {
  default := core.default.DefaultBool.default
}

end moulin_majority_full
