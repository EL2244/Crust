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

/-- [moulin_majority_full::link::line::Stand]
    Source: 'moulin/majority-full/src/link/line.rs' -/
@[discriminant isize]
inductive link.line.Stand (Out : Type) (Done : Type) where
| Waiting : Out → link.line.Stand Out Done
| Done : Done → link.line.Stand Out Done

end moulin_majority_full
