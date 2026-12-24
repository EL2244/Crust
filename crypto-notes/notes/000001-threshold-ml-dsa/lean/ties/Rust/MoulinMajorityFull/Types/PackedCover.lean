-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::cover::Covered]
    Source: 'moulin/majority-full/src/packed/cover.rs' -/
structure packed.cover.Covered (F : Type) where
  own : secret.Secret (alloc.vec.Vec F)
  told : alloc.vec.Vec F

end moulin_majority_full
