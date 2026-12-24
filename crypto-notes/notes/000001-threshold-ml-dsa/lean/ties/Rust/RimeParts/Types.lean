-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Rime.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : rime.Ext]

/-- [rime::parts::Vector]
    Source: 'rime/src/parts.rs' -/
@[reducible]
def _root_.rime.parts.Vector := wipe.Wiped arith.Pair

end rime
