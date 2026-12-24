-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Quorum
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::engine::deal::Deal]
    Source: 'moulin/majority-full/src/engine/deal.rs' -/
structure engine.deal.Deal where
  kept : Bool
  counts : Array Std.Usize 2#usize
  «to» : quorum.Side

end moulin_majority_full
