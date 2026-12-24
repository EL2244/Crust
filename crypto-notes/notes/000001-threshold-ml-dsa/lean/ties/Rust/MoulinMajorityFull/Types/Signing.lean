-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.Params
import Rust.MoulinMajorityFull.Types.Pick
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signing::Entered]
    Source: 'moulin/majority-full/src/signing.rs' -/
structure signing.Entered where
  key : fips.PublicKey
  table : pick.OffsetTable
  params : moulin_majority_full.params.Params
  slots : alloc.vec.Vec field.Fp
  gm : secret.Secret (alloc.vec.Vec field.Fp)
  sq : secret.Secret (alloc.vec.Vec field.Fq)

/-- [moulin_majority_full::signing::Attempt]
    Source: 'moulin/majority-full/src/signing.rs' -/
structure signing.Attempt where
  image : alloc.vec.Vec field.Fq
  z : alloc.vec.Vec field.Fq
  gate : secret.Secret (alloc.vec.Vec field.Fp)
  coin : secret.Secret (alloc.vec.Vec field.Fp)
  mq : secret.Secret (alloc.vec.Vec field.Fq)

/-- [moulin_majority_full::signing::Attempts]
    Source: 'moulin/majority-full/src/signing.rs' -/
structure signing.Attempts where
  entered : alloc.sync.Arc signing.Entered
  attempts : alloc.vec.Vec (Option signing.Attempt)

/-- [moulin_majority_full::signing::Signing]
    Source: 'moulin/majority-full/src/signing.rs' -/
structure signing.Signing where
  entered : alloc.sync.Arc signing.Entered
  mu : Array Std.U8 64#usize
  attempts : alloc.vec.Vec (Option signing.Attempt)

end moulin_majority_full
