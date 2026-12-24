-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::table::accumulator::Accumulator]
    Source: 'aggregate/verify/src/table/accumulator.rs' -/
structure table.accumulator.Accumulator where
  stack : layout.Stack
  cols : Std.Usize
  terms : table.terms.Terms 4#usize

end aggregate_verify
