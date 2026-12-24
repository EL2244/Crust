-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned_hash

/-- [rime::wipe::Wiped]
    Source: 'rime/src/wipe.rs' -/
@[reducible]
def _root_.rime_earned_hash.rime.wipe.Wiped (T : Type) := T

/-- [rime_earned::capped::wipe::Wiped]
    Source: 'rime-earned/src/capped/wipe.rs' -/
@[reducible]
def _root_.rime_earned_hash.capped.wipe.Wiped (T : Type) := T

end rime_earned_hash
