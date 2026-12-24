-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- Trait implementation: [core::tuple::{impl core::default::Default for (U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.glaze_helped.Pair.Insts.CoreDefaultDefault {U : Type} {T : Type} (defaultDefaultInst :
  core.default.Default U) (defaultDefaultInst1 : core.default.Default T) :
  core.default.Default (U × T) := {
  default := Pair.Insts.CoreDefaultDefault.default defaultDefaultInst
    defaultDefaultInst1
}

end glaze_helped
