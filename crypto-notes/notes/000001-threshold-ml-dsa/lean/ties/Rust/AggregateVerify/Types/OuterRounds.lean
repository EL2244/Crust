-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.OraclePlain
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::outer::rounds::Rounds]
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
structure outer.rounds.Rounds where
  chain : oracle.plain.Chain
  block : Slice Std.U64
  block_bits : Std.Usize
  taken : Std.Usize
  rest : Slice Std.U64

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::array::{closure}]
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.rounds.Rounds.array.closure (N : Std.Usize) := Unit

end aggregate_verify
