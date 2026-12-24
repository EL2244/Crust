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

/-- [aggregate_verify::api::public_key::PublicKey]
    Source: 'aggregate/verify/src/api/public_key.rs' -/
@[reducible]
def _root_.aggregate_verify.api.public_key.PublicKey := Array Std.U8 1952#usize

/-- [aggregate_verify::api::public_key::BadSignature]
    Source: 'aggregate/verify/src/api/public_key.rs' -/
@[discriminant isize]
inductive api.public_key.BadSignature where
| Index : api.public_key.BadSignature
| Signature : api.public_key.BadSignature

end aggregate_verify
