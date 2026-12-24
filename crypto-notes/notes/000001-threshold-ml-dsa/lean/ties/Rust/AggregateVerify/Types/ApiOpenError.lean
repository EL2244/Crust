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

/-- [aggregate_verify::api::open_error::OpenError]
    Source: 'aggregate/verify/src/api/open_error.rs' -/
@[discriminant isize]
inductive api.open_error.OpenError where
| WrongId : api.open_error.OpenError
| Malformed : api.open_error.OpenError
| UnknownVersion : api.open_error.OpenError

end aggregate_verify
