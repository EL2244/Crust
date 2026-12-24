-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.EngineDeal
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::dealt::Points]
    Source: 'moulin/majority-full/src/dealt.rs' -/
structure dealt.Points where
  plain : secret.Secret (alloc.vec.Vec field.Fp)
  plain_q : secret.Secret (alloc.vec.Vec field.Fq)
  kept : secret.Secret (alloc.vec.Vec field.Fp)
  kept_q : secret.Secret (alloc.vec.Vec field.Fq)

/-- [moulin_majority_full::dealt::Deals]
    Source: 'moulin/majority-full/src/dealt.rs' -/
@[reducible]
def _root_.moulin_majority_full.dealt.Deals := Array engine.deal.Deal 2#usize

/-- [moulin_majority_full::dealt::Sizes]
    Source: 'moulin/majority-full/src/dealt.rs' -/
structure dealt.Sizes where
  signs : Std.Usize
  masks : Std.Usize
  kept : Std.Usize
  kept_q : Std.Usize
  products : Std.Usize
  made : Std.Usize

end moulin_majority_full
