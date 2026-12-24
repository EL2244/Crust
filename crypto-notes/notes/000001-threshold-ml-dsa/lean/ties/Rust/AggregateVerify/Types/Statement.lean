-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::statement::Statement]
    Source: 'aggregate/verify/src/statement.rs' -/
structure statement.Statement (D : Std.Usize) where
  acc : Option ((alloc.vec.Vec (field.E D)) × (field.E D))
  payload : Slice Std.U64

/-- [aggregate_verify::statement::zeros::{closure}]
    Source: 'aggregate/verify/src/statement.rs' -/
@[reducible]
def _root_.aggregate_verify.statement.zeros.closure := Unit

end aggregate_verify
