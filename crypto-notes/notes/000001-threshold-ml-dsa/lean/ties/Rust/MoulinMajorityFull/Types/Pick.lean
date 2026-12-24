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

/-- [moulin_majority_full::pick::OffsetTable]
    Source: 'moulin/majority-full/src/pick.rs' -/
structure pick.OffsetTable where
  rows : alloc.vec.Vec (Array Std.U16 768#usize)

/-- [moulin_majority_full::pick::Pick]
    Source: 'moulin/majority-full/src/pick.rs' -/
structure pick.Pick where
  offset : Std.Usize
  w1 : alloc.vec.Vec Std.U8
  ctilde : Array Std.U8 48#usize
  c : Array Std.I64 256#usize
  cc : Array Std.I64 256#usize

end moulin_majority_full
