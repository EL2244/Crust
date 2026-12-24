-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Channel
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Fips
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Signing
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::coordinator::Relay]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
structure coordinator.Relay where
  channel : coordinator.channel.Channel
  quorum : alloc.sync.Arc moulin_majority_full.quorum.Quorum
  rid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize
  logged : Bool
  kept : Bool
  found : plan.Finding

/-- [moulin_majority_full::coordinator::Job]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Job where
| Key : task.Task → key_share.Committee → coordinator.Job
| Batch :
  task.Task →
  key_share.Committee →
  fips.PublicKey →
  Array (Array Std.U8 64#usize) 2#usize →
  coordinator.Job
| Resharing : task.Task → coordinator.Job
| Signing : signing.Signing → coordinator.Job

end moulin_majority_full
