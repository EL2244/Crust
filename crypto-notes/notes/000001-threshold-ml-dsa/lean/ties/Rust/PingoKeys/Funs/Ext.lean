-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoKeys.Types
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::ext::KEM]
    Source: 'glaze/shared/src/ext.rs' -/
@[global_simps, irreducible] def _root_.pingo.ext.KEM : Std.Usize := 1568#usize

/-- [pingo::ext::IDENTITY]
    Source: 'glaze/shared/src/ext.rs' -/
@[global_simps, irreducible] def _root_.pingo.ext.IDENTITY : Std.Usize := 2592#usize

/-- [pingo::ext::SIGNATURE]
    Source: 'glaze/shared/src/ext.rs' -/
@[global_simps, irreducible] def _root_.pingo.ext.SIGNATURE : Std.Usize := 4627#usize

end pingo
