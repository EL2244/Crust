-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Pins
import Rust.AggregateVerify.Types.PinsPin
import Rust.AggregateVerify.Types.SystemsSystem
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::systems::Systems]
    Source: 'aggregate/verify/src/systems.rs' -/
structure systems.Systems where
  version : header.Version
  pins : alloc.vec.Vec aggregate_verify.pins.SystemPin
  below : alloc.vec.Vec aggregate_verify.pins.pin.Pin
  there : alloc.vec.Vec (Option ((systems.system.System 4#usize) ×
    (alloc.vec.Vec (Option Std.Usize))))

/-- Trait declaration: [aggregate_verify::systems::Source]
    Source: 'aggregate/verify/src/systems.rs' -/
structure systems.Source (Self : Type) where
  pins : Self → Result (Slice aggregate_verify.pins.SystemPin)
  ready : Self → Std.Usize → Result (Option ((systems.system.System 4#usize) ×
    (alloc.vec.Vec (Option Std.Usize))))
  pins_below : Self → Result (Slice aggregate_verify.pins.pin.Pin)

end aggregate_verify
