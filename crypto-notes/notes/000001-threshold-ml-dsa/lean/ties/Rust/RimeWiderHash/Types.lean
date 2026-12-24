-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.AllLive.Funs
import Rust.Rime.Funs
import Rust.MldsaListed.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider_hash

/-- [rime_wider::wipe::Wiped]
    Source: 'rime-wider/src/wipe.rs' -/
@[reducible]
def _root_.rime_wider_hash.wipe.Wiped (T : Type) := T

end rime_wider_hash
