-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::ext::KEY_BYTES]
    Source: 'gyre-helped/src/ext.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.ext.KEY_BYTES : Std.Usize := 1568#usize

/-- [gyre_helped::ext::CIPHERTEXT_BYTES]
    Source: 'gyre-helped/src/ext.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.ext.CIPHERTEXT_BYTES : Std.Usize := 1568#usize

end gyre_helped
