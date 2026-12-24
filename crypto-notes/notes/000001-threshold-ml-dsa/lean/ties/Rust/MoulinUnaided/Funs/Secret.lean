-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::secret::erase]:
    Source: 'moulin/unaided/src/secret.rs' -/
def _root_.moulin_unaided.secret.erase
  (seed : Array Std.U8 64#usize) : Result (Array Std.U8 64#usize) := do
  let seed1 := Array.repeat 64#usize 0#u8
  let _ ← core.hint.black_box seed1
  ok seed1

end moulin_unaided
