-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::slots::SlotReader]
    Source: 'moulin/majority-full/src/packed/slots.rs' -/
structure packed.slots.SlotReader (F : Type) where
  weights : alloc.vec.Vec (alloc.vec.Vec F)

end moulin_majority_full
