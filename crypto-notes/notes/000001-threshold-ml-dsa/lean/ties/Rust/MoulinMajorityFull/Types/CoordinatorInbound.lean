-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::coordinator::Inbound]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
structure coordinator.Inbound where
  common : alloc.sync.Arc (alloc.vec.Vec Std.U8)
  held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))

/-- [moulin_majority_full::coordinator::Outbound]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
structure coordinator.Outbound where
  fields : alloc.vec.Vec wire.Field
  data : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  last : Bool
  logged : Bool
  kept : Bool

end moulin_majority_full
