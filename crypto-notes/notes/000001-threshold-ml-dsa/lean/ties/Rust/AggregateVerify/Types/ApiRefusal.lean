-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::api::refusal::Refusal]
    Source: 'aggregate/verify/src/api/refusal.rs' -/
@[discriminant isize]
inductive api.refusal.Refusal where
| Unsupported : api.refusal.Refusal
| Length : api.refusal.Refusal
| Bitmap : api.refusal.Refusal
| TooDeep : api.refusal.Refusal
| Cover : api.refusal.Refusal
| BelowNeed : api.refusal.Refusal
| Proof : base.Error → api.refusal.Refusal

end aggregate_verify
