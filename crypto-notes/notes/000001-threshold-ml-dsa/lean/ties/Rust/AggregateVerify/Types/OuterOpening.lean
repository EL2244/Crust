-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::outer::opening::Batched]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
structure outer.opening.Batched where
  n : Std.Usize
  samples : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2))
  queries : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec Std.U64))

/-- [aggregate_verify::outer::opening::Opened]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
structure outer.opening.Opened where
  point : alloc.vec.Vec subfield.S2
  claim : subfield.S2
  batched : alloc.vec.Vec outer.opening.Batched
  table : alloc.vec.Vec subfield.S2
  n : Std.Usize

/-- [aggregate_verify::outer::opening::Points]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.Points := Array (Array subfield.S2 2#usize) 5#usize

/-- [aggregate_verify::outer::opening::Served]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
structure outer.opening.Served where
  points : outer.opening.Points
  values : Array subfield.S2 5#usize

/-- [aggregate_verify::outer::opening::Merged]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
structure outer.opening.Merged where
  g : subfield.S2
  z : subfield.S2
  y : subfield.S2

/-- [aggregate_verify::outer::opening::State]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
structure outer.opening.State where
  claim : subfield.S2
  drawn : alloc.vec.Vec subfield.S2
  merged : alloc.vec.Vec outer.opening.Merged
  batched : alloc.vec.Vec outer.opening.Batched
  ahead : outer.opening.Points
  sent : Array (Array subfield.S2 2#usize) 5#usize
  served : outer.opening.Served

/-- [aggregate_verify::outer::opening::Fold]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
structure outer.opening.Fold where
  r : alloc.vec.Vec subfield.S2
  beta : alloc.vec.Vec subfield.S2

/-- [aggregate_verify::outer::opening::Queries]
    Source: 'aggregate/verify/src/outer/opening.rs' -/
structure outer.opening.Queries where
  xs : alloc.vec.Vec Std.U64
  distinct : alloc.vec.Vec Std.U64
  coins : alloc.vec.Vec subfield.S2
  samples : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2))

end aggregate_verify
