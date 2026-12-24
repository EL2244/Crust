-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Chain
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Batch
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.ParticipantRuns
import Rust.MoulinMajorityFull.Types.ResharingApproval
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait declaration: [moulin_majority_full::participant::Disk]
    Source: 'moulin/majority-full/src/participant.rs' -/
structure participant.Disk (Self : Type) where
  read : Self → Array Std.U8 64#usize → Result (Option (secret.Secret
    (alloc.vec.Vec Std.U8)))
  lacks : Self → Array Std.U8 64#usize → Result Bool
  create : Self → Array Std.U8 64#usize → Slice Std.U8 → Result Bool

/-- Trait declaration: [moulin_majority_full::participant::Filled]
    Source: 'moulin/majority-full/src/participant.rs' -/
structure participant.Filled (Self : Type) where
  filled : Self → Result Bool

/-- [moulin_majority_full::participant::Need]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[discriminant isize]
inductive participant.Need where
| Key : key_share.Committee → participant.Need
| Batch : key_share.KeyShare → participant.Need
| Reshare : key_share.KeyShare → key_share.Committee → participant.Need
| Join : resharing.approval.Joining → participant.Need

/-- [moulin_majority_full::participant::Run]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[reducible]
def _root_.moulin_majority_full.participant.Run := Std.U64

/-- [moulin_majority_full::participant::Step]
    Source: 'moulin/majority-full/src/participant.rs' -/
@[discriminant isize]
inductive participant.Step where
| Send : alloc.vec.Vec Std.U8 → participant.Step
| Report : alloc.vec.Vec Std.U8 → participant.Step
| Ready : participant.Step
| Last : alloc.vec.Vec Std.U8 → participant.Step
| Rejected : participant.Step
| Complaint : alloc.vec.Vec Std.U8 → participant.Step
| Listen : participant.Step
| Reshared : alloc.vec.Vec Std.U8 → participant.Step

/-- [moulin_majority_full::participant::Participant]
    Source: 'moulin/majority-full/src/participant.rs' -/
structure participant.Participant where
  host : participant.host.Host
  committee : key_share.Committee
  key_generations : Std.U64
  messages : alloc.collections.btree.map.BTreeMap (Array Std.U8 64#usize) Unit
    Global
  signings : alloc.collections.btree.map.BTreeMap participant.Run (Array Std.U8
    64#usize) Global
  resharings : resharing.approval.Approvals
  waiting : alloc.collections.btree.map.BTreeMap participant.Run
    (participant.Run × Std.Usize × (participant.host.Chain
    participant.runs.Done)) Global
  ready : alloc.collections.btree.map.BTreeMap participant.Run batch.Ready
    Global
  started : Std.U64

end moulin_majority_full
