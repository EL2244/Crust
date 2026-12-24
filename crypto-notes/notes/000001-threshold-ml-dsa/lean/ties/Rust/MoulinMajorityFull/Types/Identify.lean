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

/-- [moulin_majority_full::identify::Column]
    Source: 'moulin/majority-full/src/identify.rs' -/
@[discriminant isize]
inductive identify.Column where
| P : alloc.vec.Vec field.Fp → identify.Column
| Q : alloc.vec.Vec field.Fq → identify.Column

/-- [moulin_majority_full::identify::Misfit]
    Source: 'moulin/majority-full/src/identify.rs' -/
structure identify.Misfit where
  parties : alloc.vec.Vec Std.U8
  degree : Std.Usize
  values : alloc.vec.Vec identify.Column

/-- [moulin_majority_full::identify::Verdict]
    Source: 'moulin/majority-full/src/identify.rs' -/
structure identify.Verdict where
  cheaters : alloc.vec.Vec Std.U8
  misfits : Bool
  suspects : alloc.vec.Vec Std.U8

/-- [moulin_majority_full::identify::Fit]
    Source: 'moulin/majority-full/src/identify.rs' -/
structure identify.Fit (F : Type) where
  base : Std.Usize
  weights : alloc.vec.Vec (alloc.vec.Vec F)

end moulin_majority_full
