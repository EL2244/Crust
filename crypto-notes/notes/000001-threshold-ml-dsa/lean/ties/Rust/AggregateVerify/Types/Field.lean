-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Clmul
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::field::E]
    Source: 'aggregate/verify/src/field.rs' -/
@[reducible]
def _root_.aggregate_verify.field.E (D : Std.Usize) := Array Std.U64 D

/-- [aggregate_verify::field::Wide]
    Source: 'aggregate/verify/src/field.rs' -/
structure field.Wide (D : Std.Usize) where
  c : Array clmul.imp.V 7#usize

end aggregate_verify
