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

/-- [moulin_majority_full::ntt::Roots]
    Source: 'moulin/majority-full/src/ntt.rs' -/
structure ntt.Roots where
  twist : Array field.Fp 256#usize
  untwist : Array field.Fp 256#usize
  omega : Array field.Fp 128#usize
  inverse : Array field.Fp 128#usize

end moulin_majority_full
