-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.KeyShare
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::signer::values::Report]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Report := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::Title]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Title := Array Std.U8 64#usize

/-- [moulin_majority_full::signer::values::Holding]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Holding := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::Committee]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Committee := key_share.Committee

/-- [moulin_majority_full::signer::values::Kept]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Kept := Array (Array Std.U8 64#usize) 3#usize

/-- [moulin_majority_full::signer::values::Reported]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
structure signer.values.Reported where
  committee : signer.values.Committee
  report : alloc.vec.Vec Std.U8
  «name» : Array Std.U8 64#usize
  holding : signer.values.Holding

/-- [moulin_majority_full::signer::values::PublicKey]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.PublicKey := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::Signature]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Signature := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::GroupKey]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
structure signer.values.GroupKey where
  reported : signer.values.Reported
  «public» : signer.values.PublicKey
  hash : Array Std.U8 64#usize
  certificate : signer.values.Signature

/-- [moulin_majority_full::signer::values::Message]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Message := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::Task]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Task := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::Opening]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.Opening := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::HostKey]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[reducible]
def _root_.moulin_majority_full.signer.values.HostKey := alloc.vec.Vec Std.U8

/-- [moulin_majority_full::signer::values::Asks]
    Source: 'moulin/majority-full/src/signer/values.rs' -/
@[discriminant isize]
inductive signer.values.Asks where
| KeyGeneration : signer.values.Asks
| Batch :
  Array Std.U8 64#usize →
  alloc.vec.Vec Std.U8 →
  Std.U8 →
  signer.values.Asks
| Resharing :
  Array Std.U8 64#usize →
  alloc.vec.Vec Std.U8 →
  Array Std.U8 64#usize →
  signer.values.Asks

end moulin_majority_full
