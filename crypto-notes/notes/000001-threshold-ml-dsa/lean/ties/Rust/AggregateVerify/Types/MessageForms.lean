-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::made::{closure}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.Message.made.closure := Unit

end aggregate_verify
