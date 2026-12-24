-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoKeys.Models
import Rust.Std.Extra.Cow
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- Trait implementation: [core::borrow::{impl core::borrow::Borrow<T> for &'_0 T}]
    Source: 'core/src/borrow.rs' -/
@[reducible]
def _root_.pingo.Shared0T.Insts.CoreBorrowBorrow (T : Type) : core.borrow.Borrow T T := {
  borrow := Shared0T.Insts.CoreBorrowBorrow.borrow
}

end pingo
