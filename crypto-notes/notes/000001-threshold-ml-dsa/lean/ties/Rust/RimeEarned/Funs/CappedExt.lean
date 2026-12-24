-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::capped::ext::IDENTITY]
    Source: 'rime-earned/src/capped/ext.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.capped.ext.IDENTITY : Std.Usize := 2592#usize

/-- [rime_earned::capped::ext::SIGNATURE]
    Source: 'rime-earned/src/capped/ext.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.capped.ext.SIGNATURE : Std.Usize := 4627#usize

/-- [rime_earned::capped::ext::KEM]
    Source: 'rime-earned/src/capped/ext.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.capped.ext.KEM : Std.Usize := 1568#usize

end rime_earned
