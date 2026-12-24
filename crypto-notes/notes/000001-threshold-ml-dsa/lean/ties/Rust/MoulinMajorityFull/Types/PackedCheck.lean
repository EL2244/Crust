-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedClaims
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::check::Folded]
    Source: 'moulin/majority-full/src/packed/check.rs' -/
structure packed.check.Folded where
  x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  y : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  xk : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  yk : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  z : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))

/-- [moulin_majority_full::packed::check::Lists]
    Source: 'moulin/majority-full/src/packed/check.rs' -/
structure packed.check.Lists where
  first : packed.claims.FirstPart
  xk : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  yk : secret.Secret (alloc.vec.Vec field.Fp)
  z : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  mu : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  weight : secret.Secret (alloc.vec.Vec field.Fp)

/-- [moulin_majority_full::packed::check::GateRows]
    Source: 'moulin/majority-full/src/packed/check.rs' -/
structure packed.check.GateRows where
  first : alloc.vec.Vec field.Fp
  plain : alloc.vec.Vec field.Fp
  kept : alloc.vec.Vec field.Fp
  kept_p : alloc.vec.Vec field.Fp
  kept_q : alloc.vec.Vec field.Fq

end moulin_majority_full
