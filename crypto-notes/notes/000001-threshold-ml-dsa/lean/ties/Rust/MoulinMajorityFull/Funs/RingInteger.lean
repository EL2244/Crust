-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Ring
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [moulin_majority_full::ring::integer::{impl core::clone::Clone for moulin_majority_full::ring::integer::Held}]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[reducible]
def _root_.moulin_majority_full.ring.integer.Held.Insts.CoreCloneClone : core.clone.Clone ring.integer.Held
  := {
  clone := ring.integer.Held.Insts.CoreCloneClone.clone
}

end moulin_majority_full
