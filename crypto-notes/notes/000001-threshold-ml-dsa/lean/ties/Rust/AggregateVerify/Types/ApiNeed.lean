-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Plain
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::api::need::Need]
    Source: 'aggregate/verify/src/api/need.rs' -/
@[discriminant isize]
inductive api.need.Need where
| MoreThan : Std.U32 → Std.U32 → api.need.Need
| AtLeast :
  core.num.nonzero.NonZero Std.U64 core.num.niche_types.NonZeroU64Inner →
  api.need.Need

end aggregate_verify
