-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::table::own::Own]
    Source: 'aggregate/verify/src/table/own.rs' -/
structure table.own.Own where
  list : table.terms.Terms 4#usize
  lanes : Option (Std.U32 × (table.terms.Terms 4#usize))

/-- [aggregate_verify::table::own::lifted::{closure}]
    Source: 'aggregate/verify/src/table/own.rs' -/
@[reducible]
def _root_.aggregate_verify.table.own.lifted.closure := Unit

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value::{closure}]
    Source: 'aggregate/verify/src/table/own.rs' -/
@[reducible]
def _root_.aggregate_verify.table.own.Own.value.closure := Unit

end aggregate_verify
