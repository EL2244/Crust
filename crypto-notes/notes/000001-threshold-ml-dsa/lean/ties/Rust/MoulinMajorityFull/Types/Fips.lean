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

/-- [moulin_majority_full::fips::Matrix]
    Source: 'moulin/majority-full/src/fips.rs' -/
structure fips.Matrix where
  rho : Array Std.U8 32#usize
  entries : alloc.vec.Vec field.Fq

/-- [moulin_majority_full::fips::PublicKey]
    Source: 'moulin/majority-full/src/fips.rs' -/
structure fips.PublicKey where
  matrix : fips.Matrix
  t : alloc.vec.Vec field.Fq
  bytes : Array Std.U8 1952#usize

/-- [moulin_majority_full::fips::Challenge]
    Source: 'moulin/majority-full/src/fips.rs' -/
@[reducible]
def _root_.moulin_majority_full.fips.Challenge := Array field.Fq 256#usize

end moulin_majority_full
