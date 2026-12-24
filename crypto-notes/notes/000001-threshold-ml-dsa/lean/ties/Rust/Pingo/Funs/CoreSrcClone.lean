-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- Trait implementation: [core::clone::impls::{impl core::clone::Clone for &'_0 T}]
    Source: 'core/src/clone.rs' -/
@[reducible]
def _root_.pingo.Shared0T.Insts.CoreCloneClone (T : Type) : core.clone.Clone T := {
  clone := core.clone.impls.CloneShared.clone
}

end pingo
