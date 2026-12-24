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

/-- Trait implementation: [core::array::{impl core::borrow::Borrow<[T]> for [T; N]}]
    Source: 'core/src/array/mod.rs' -/
@[reducible]
def _root_.pingo.Array.Insts.CoreBorrowBorrowSlice (T : Type) (N : Std.Usize) :
  core.borrow.Borrow (Array T N) (Slice T) := {
  borrow := Array.Insts.CoreBorrowBorrowSlice.borrow
}

end pingo
