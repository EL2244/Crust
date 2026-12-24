-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.OuterParams
import Rust.AggregateVerify.Types.TableAccumulator
import Rust.AggregateVerify.Types.TableOwn
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::systems::system::System]
    Source: 'aggregate/verify/src/systems/system.rs' -/
structure systems.system.System (D : Std.Usize) where
  params : alloc.vec.Vec outer.params.Params
  own : Option (alloc.sync.Arc table.own.Own)
  stack : layout.Stack
  terms : table.terms.Terms D
  accumulator : Option (alloc.sync.Arc table.accumulator.Accumulator)

end aggregate_verify
