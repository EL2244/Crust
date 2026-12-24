-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::key_share::Committee]
    Source: 'moulin/majority-full/src/key_share.rs' -/
@[reducible]
def _root_.moulin_majority_full.key_share.Committee := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::key_share::KeyShare]
    Source: 'moulin/majority-full/src/key_share.rs' -/
structure key_share.KeyShare where
  «name» : Array Std.U8 64#usize
  committee : key_share.Committee
  party : Std.U8
  key : fips.PublicKey
  origin : alloc.vec.Vec Std.U8
  share : secret.Secret (alloc.vec.Vec field.Fp)
  share_q : secret.Secret (alloc.vec.Vec field.Fq)
  keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8))

/-- [moulin_majority_full::key_share::Report]
    Source: 'moulin/majority-full/src/key_share.rs' -/
structure key_share.Report where
  committee : Array Std.U8 64#usize
  «name» : Array Std.U8 64#usize
  key : fips.PublicKey
  old : Option (Array Std.U8 64#usize)

end moulin_majority_full
