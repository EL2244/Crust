-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedKeys.Types
import Rust.PingoHelpedKeys.Funs.Rows
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::of]:
    Source: 'glaze/helped/src/nonce.rs' -/
def _root_.glaze_helped.nonce.Samplers.of (row : rows.Row) : Result nonce.Samplers := do
  let d ← rows.Row.shaping row
  nonce.Samplers.with d.row row.cell

end glaze_helped
