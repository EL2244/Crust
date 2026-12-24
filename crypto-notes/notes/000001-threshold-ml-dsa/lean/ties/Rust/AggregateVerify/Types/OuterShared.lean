-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterEmbed
import Rust.AggregateVerify.Types.OuterOpening
import Rust.AggregateVerify.Types.OuterRounds
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::outer::shared::Failed]
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[discriminant isize]
inductive outer.shared.Failed where
| Shape : outer.shared.Failed
| Length : outer.shared.Failed
| Check : base.Check → outer.shared.Failed

/-- [aggregate_verify::outer::shared::Transcript]
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.shared.Transcript := outer.rounds.Rounds

/-- [aggregate_verify::outer::shared::First]
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.First :=
  Array Std.U64 4#usize × outer.opening.Points × Array (Array subfield.S2
  2#usize) 5#usize

/-- [aggregate_verify::outer::shared::Projection]
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.shared.Projection := outer.embed.Lam

end aggregate_verify
