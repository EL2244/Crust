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

/-- [moulin_majority_full::moved::Moved]
    Source: 'moulin/majority-full/src/moved.rs' -/
structure moved.Moved where
  dq : alloc.vec.Vec field.Fq
  db : alloc.vec.Vec field.Fp
  dw : alloc.vec.Vec field.Fq

end moulin_majority_full
