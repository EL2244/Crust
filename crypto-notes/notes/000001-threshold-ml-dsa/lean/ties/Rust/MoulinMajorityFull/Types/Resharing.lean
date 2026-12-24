-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::resharing::Opened]
    Source: 'moulin/majority-full/src/resharing.rs' -/
structure resharing.Opened where
  d : ((alloc.vec.Vec field.Fp) × (alloc.vec.Vec field.Fq))
  r : ((field.Ext field.Fp 16#usize 7#usize) × (field.Ext field.Fq 32#usize
    5#usize))

end moulin_majority_full
