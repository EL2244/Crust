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

/-- [aggregate_verify::api::message::Message]
    Source: 'aggregate/verify/src/api/message.rs' -/
structure api.message.Message where
  len : Std.Usize
  words : Array Std.U64 27#usize
  mprime : Array Std.U8 208#usize

/-- [aggregate_verify::api::message::PreHash]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[discriminant isize]
inductive api.message.PreHash where
| Sha512 : api.message.PreHash
| Sha3_512 : api.message.PreHash
| Shake256 : api.message.PreHash

/-- [aggregate_verify::api::message::TooLong]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.TooLong := Unit

end aggregate_verify
