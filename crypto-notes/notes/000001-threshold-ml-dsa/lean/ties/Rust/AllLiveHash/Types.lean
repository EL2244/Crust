-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live_hash

/-- [all_live::wipe::Wiped]
    Source: 'all-live/src/wipe.rs' -/
@[reducible]
def _root_.all_live_hash.wipe.Wiped (T : Type) := T

end all_live_hash
