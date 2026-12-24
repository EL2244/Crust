-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Channel
import Rust.MoulinMajorityFull.Models.CourseTypes
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Replay
import Rust.MoulinMajorityFull.Types.Signing
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::coordinator::Finished]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Finished where
| Key : Array Std.U8 64#usize → coordinator.Finished
| Batch :
  Array Std.U8 64#usize →
  Array Std.U8 64#usize →
  signing.Attempts →
  coordinator.Finished
| Signing : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Finished

/-- [moulin_majority_full::coordinator::Turn]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn where
| Round : coordinator.Turn
| Stored : coordinator.Turn
| Ready : coordinator.Turn
| Signed : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn

/-- [moulin_majority_full::coordinator::Ready]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
structure coordinator.Ready where
  rid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize
  attempts : signing.Attempts

/-- [moulin_majority_full::coordinator::Gathered]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Gathered where
| Entries : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Gathered
| Sums : alloc.vec.Vec (alloc.vec.Vec Std.U64) → coordinator.Gathered
| Revealed : coordinator.Gathered
| Read : alloc.vec.Vec field.Fp → alloc.vec.Vec Std.U8 → coordinator.Gathered
| Decoded : packed.deal.Decoded → coordinator.Gathered

/-- [moulin_majority_full::coordinator::Round]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
structure coordinator.Round where
  fields : alloc.vec.Vec wire.Field
  quorum : alloc.sync.Arc moulin_majority_full.quorum.Quorum
  gathered : alloc.vec.Vec coordinator.Gathered
  taken : alloc.vec.Vec Bool

/-- [moulin_majority_full::coordinator::Coordinator]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
structure coordinator.Coordinator where
  quorum : alloc.sync.Arc moulin_majority_full.quorum.Quorum
  whole : alloc.sync.Arc moulin_majority_full.quorum.Quorum
  steps : Option coordinator.channel.Course
  round : Option coordinator.Round
  done : Option coordinator.Turn
  ready : Option coordinator.Ready
  «name» : Option (Array Std.U8 64#usize)
  last : Bool
  opened : Std.Usize
  readers : core.ops.range.Range Std.Usize
  log : Option replay.Log
  inquiry : Option replay.Inquiry
  found : plan.Finding
  noted : alloc.vec.Vec Std.Usize
  failed : coordinator.channel.Flag

end moulin_majority_full
