-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::sums::Layout]
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
structure packed.sums.Layout where
  dealers : alloc.vec.Vec Std.U8
  parties : alloc.vec.Vec Std.U8
  degree : Std.Usize
  width : Std.Usize
  count : Std.Usize
  telling : alloc.vec.Vec Bool
  starts : alloc.vec.Vec Std.Usize

/-- [moulin_majority_full::packed::sums::Dealt]
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
structure packed.sums.Dealt (F : Type) where
  own : secret.Secret (alloc.vec.Vec F)
  entries : alloc.vec.Vec F
  «at» : secret.Secret (alloc.vec.Vec F)

/-- [moulin_majority_full::packed::sums::Turn]
    Source: 'moulin/majority-full/src/packed/sums.rs' -/
structure packed.sums.Turn (F : Type) where
  fixing : alloc.vec.Vec Std.Usize
  parties_at : alloc.vec.Vec Std.Usize
  told_at : alloc.vec.Vec Std.Usize
  to_own : alloc.vec.Vec F
  to_told : alloc.vec.Vec (alloc.vec.Vec F)
  to_at : alloc.vec.Vec (alloc.vec.Vec F)

end moulin_majority_full
