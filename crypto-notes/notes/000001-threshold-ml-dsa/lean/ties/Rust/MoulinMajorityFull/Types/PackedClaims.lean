-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::packed::claims::FirstPart]
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
structure packed.claims.FirstPart where
  x : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  y : secret.Secret (alloc.vec.Vec field.Fp)
  «at» : Std.Usize
  tail : alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize)
  z : secret.Secret (alloc.vec.Vec (field.Ext field.Fp 8#usize 7#usize))
  top : field.Ext field.Fp 8#usize 7#usize

/-- Trait declaration: [moulin_majority_full::packed::claims::Reveals]
    Source: 'moulin/majority-full/src/packed/claims.rs' -/
structure packed.claims.Reveals (Self : Type) where
  reveals : Self → Result Std.Usize
  kind : Self → Std.Usize → Result packed.reveal.Kind
  values : Self → Std.Usize → Result Std.Usize
  pairs : Self → Std.Usize → Result Std.Usize
  pair : Self → Std.Usize → Std.Usize → Std.Usize → Std.Usize → Result field.Fp
  v : Self → Std.Usize → Std.Usize → Result field.Fp
  out : Self → Std.Usize → Std.Usize → Result field.Fp

end moulin_majority_full
