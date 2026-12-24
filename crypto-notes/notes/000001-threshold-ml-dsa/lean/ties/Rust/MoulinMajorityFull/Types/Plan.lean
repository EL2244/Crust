-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Identify
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::plan::Finding]
    Source: 'moulin/majority-full/src/plan.rs' -/
structure plan.Finding where
  cheaters : alloc.vec.Vec Std.U8
  pairs : alloc.vec.Vec (Std.U8 × Std.U8)
  silent : alloc.vec.Vec Std.U8
  misfit : Option identify.Misfit

/-- [moulin_majority_full::plan::Pick]
    Source: 'moulin/majority-full/src/plan.rs' -/
structure plan.Pick where
  parties : alloc.vec.Vec Std.U8
  attempts : Std.Usize
  wide : Bool
  allowed : alloc.vec.Vec Std.U8

/-- [moulin_majority_full::plan::Plan]
    Source: 'moulin/majority-full/src/plan.rs' -/
structure plan.Plan where
  n : Std.Usize
  t : Std.Usize
  f : Std.Usize
  attempts : Std.Usize
  failed : Bool
  identified : alloc.vec.Vec Std.U8
  pairs : alloc.vec.Vec (Std.U8 × Std.U8)
  queue : alloc.vec.Vec Std.U8
  suspects : alloc.vec.Vec Std.U8
  matched : alloc.vec.Vec (Std.U8 × Std.U8)
  wide : Bool
  stuck : Bool
  bounded : Bool
  work : Std.Usize

/-- [moulin_majority_full::plan::Cover]
    Source: 'moulin/majority-full/src/plan.rs' -/
@[discriminant isize]
inductive plan.Cover where
| Found : Std.U128 → plan.Cover
| Over : plan.Cover
| Unknown : plan.Cover

/-- [moulin_majority_full::plan::Best]
    Source: 'moulin/majority-full/src/plan.rs' -/
structure plan.Best where
  cover : Std.U128
  found : Bool
  limit : Std.Usize

end moulin_majority_full
