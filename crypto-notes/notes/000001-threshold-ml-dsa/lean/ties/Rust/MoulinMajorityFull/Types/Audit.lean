-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::audit::Rounding]
    Source: 'moulin/majority-full/src/audit.rs' -/
structure audit.Rounding where
  params : moulin_majority_full.params.Params
  f : Std.Usize
  rid : Array Std.U8 64#usize
  first_salt : Array Std.U8 64#usize

/-- [moulin_majority_full::audit::Drawn]
    Source: 'moulin/majority-full/src/audit.rs' -/
structure audit.Drawn where
  audited : alloc.vec.Vec Std.Usize
  live : alloc.vec.Vec Std.Usize
  rows : alloc.vec.Vec Std.U8
  signers : Bool

end moulin_majority_full
