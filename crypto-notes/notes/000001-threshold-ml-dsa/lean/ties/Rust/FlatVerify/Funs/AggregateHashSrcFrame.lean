-- Written by code/translate.sh from the crate aggregate-flat-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify.Types
import Rust.FlatVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify

variable [X : aggregate_flat_verify.Ext]

/-- [aggregate_hash::frame::KEY_BYTES]
    Source: 'aggregate/hash/src/frame.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify.aggregate_hash.frame.KEY_BYTES : Std.Usize := 1952#usize

end aggregate_flat_verify
