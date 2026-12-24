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

/-- [aggregate_verify::table::eval::Tables]
    Source: 'aggregate/verify/src/table/eval.rs' -/
structure table.eval.Tables (D : Std.Usize) where
  col_hi : alloc.vec.Vec (field.E D)
  row_hi : Array (alloc.vec.Vec (field.E D)) 2#usize
  outer : Array (alloc.vec.Vec (field.E D)) 2#usize
  ty_eq : alloc.vec.Vec (field.E D)

/-- [aggregate_verify::table::eval::is_word::{closure}]
    Source: 'aggregate/verify/src/table/eval.rs' -/
@[reducible]
def _root_.aggregate_verify.table.eval.is_word.closure (D : Std.Usize) := Unit

end aggregate_verify
