-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Batch
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.ResharingApproval
import Rust.MoulinMajorityFull.Types.Signing
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::participant::runs::Done]
    Source: 'moulin/majority-full/src/participant/runs.rs' -/
@[discriminant isize]
inductive participant.runs.Done where
| Key : alloc.vec.Vec Std.U8 → participant.runs.Done
| Batch : batch.Ready → participant.runs.Done
| Signing : Option (alloc.vec.Vec Std.U8) → participant.runs.Done
| Reshared : alloc.vec.Vec Std.U8 → participant.runs.Done
| Helped : alloc.vec.Vec Std.U8 → participant.runs.Done

/-- [moulin_majority_full::participant::runs::Duty]
    Source: 'moulin/majority-full/src/participant/runs.rs' -/
@[discriminant isize]
inductive participant.runs.Duty where
| Key : task.Task → Std.Usize → key_share.Committee → participant.runs.Duty
| Batch : task.Task → Std.Usize → key_share.KeyShare → participant.runs.Duty
| Reshare :
  task.Task →
  Std.Usize →
  key_share.KeyShare →
  key_share.Committee →
  participant.runs.Duty
| Join :
  task.Task →
  Std.Usize →
  resharing.approval.Joining →
  participant.runs.Duty
| Signing : link.Base → signing.Signing → participant.runs.Duty

end moulin_majority_full
