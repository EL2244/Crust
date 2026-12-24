-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Dealt
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::engine::check::Long]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
structure engine.check.Long where
  sums : Array Std.U128 8#usize

/-- [moulin_majority_full::engine::check::Row]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
structure engine.check.Row (L : Std.Usize) where
  held : Array ring.integer.Held L

/-- [moulin_majority_full::engine::check::Extension]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
structure engine.check.Extension where
  down : alloc.vec.Vec ring.integer.Held
  twist : alloc.vec.Vec ring.integer.Held
  up : alloc.vec.Vec ring.integer.Held

/-- [moulin_majority_full::engine::check::Check]
    Source: 'moulin/majority-full/src/engine/check.rs' -/
structure engine.check.Check where
  products : Std.Usize
  points : dealt.Points
  x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  y : secret.Secret (alloc.vec.Vec field.Fp)
  folded_x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  folded_y : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  z : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  kept_fits : secret.Secret (alloc.vec.Vec Std.U8)
  plain_fit : secret.Secret (alloc.vec.Vec Std.U8)

end moulin_majority_full
