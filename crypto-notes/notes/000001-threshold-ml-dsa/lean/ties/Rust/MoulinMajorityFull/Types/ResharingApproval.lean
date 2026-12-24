-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.KeyShare
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::resharing::approval::Joining]
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
structure resharing.approval.Joining where
  old : key_share.Committee
  new : key_share.Committee
  key : alloc.sync.Arc fips.PublicKey

/-- [moulin_majority_full::resharing::approval::Approvals]
    Source: 'moulin/majority-full/src/resharing/approval.rs' -/
structure resharing.approval.Approvals where
  old : alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) × (Array
    Std.U8 64#usize)) (key_share.Committee × Std.U64) Global
  new : alloc.collections.btree.map.BTreeMap ((Array Std.U8 64#usize) × (Array
    Std.U8 64#usize)) (resharing.approval.Joining × Std.U64) Global

end moulin_majority_full
