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

/-- [moulin_majority_full::task::Kind]
    Source: 'moulin/majority-full/src/task.rs' -/
@[discriminant isize [1,2,3,4]]
inductive task.Kind where
| KeyGeneration : task.Kind
| Batch : task.Kind
| Resharing : task.Kind
| Packed : task.Kind

/-- [moulin_majority_full::task::Task]
    Source: 'moulin/majority-full/src/task.rs' -/
structure task.Task where
  kind : task.Kind
  attempts : Std.U8
  committee : Array Std.U8 64#usize
  parties : alloc.vec.Vec Std.U8
  key_share : Option (Array Std.U8 64#usize)
  new : Option (Array Std.U8 64#usize)
  key : Option (Array Std.U8 64#usize)
  k : Std.U8
  w : Std.U8

end moulin_majority_full
