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

/-- [moulin_majority_full::packed::shape::Shape]
    Source: 'moulin/majority-full/src/packed/shape.rs' -/
structure packed.shape.Shape where
  parties : alloc.vec.Vec Std.U8
  f : Std.Usize
  k : Std.Usize
  w : Std.Usize

end moulin_majority_full
