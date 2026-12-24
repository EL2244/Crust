-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.CourseTypes
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Task
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::replay::Part]
    Source: 'moulin/majority-full/src/replay.rs' -/
@[discriminant isize]
inductive replay.Part where
| Bytes : alloc.vec.Vec (alloc.vec.Vec Std.U8) → replay.Part
| Given :
  alloc.sync.Arc packed.given.Gives →
  alloc.vec.Vec packed.reveal.Reveal →
  alloc.vec.Vec (alloc.vec.Vec Std.U8) →
  replay.Part

/-- [moulin_majority_full::replay::Kept]
    Source: 'moulin/majority-full/src/replay.rs' -/
structure replay.Kept where
  places : Std.Usize
  parts : alloc.vec.Vec replay.Part
  odd : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))

/-- [moulin_majority_full::replay::Log]
    Source: 'moulin/majority-full/src/replay.rs' -/
structure replay.Log where
  task : moulin_majority_full.task.Task
  quorum : alloc.sync.Arc moulin_majority_full.quorum.Quorum
  params : Std.Usize
  sent : alloc.vec.Vec (alloc.vec.Vec (Option (Array Std.U8 64#usize)))
  commons : alloc.vec.Vec (alloc.sync.Arc (alloc.vec.Vec Std.U8))
  deal : alloc.vec.Vec wire.Field
  told : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  privates : alloc.vec.Vec replay.Kept
  fields : alloc.vec.Vec wire.Field

/-- [moulin_majority_full::replay::Inquiry]
    Source: 'moulin/majority-full/src/replay.rs' -/
structure replay.Inquiry where
  log : replay.Log
  given : alloc.vec.Vec (alloc.vec.Vec (Option (Array (alloc.vec.Vec field.Fp)
    3#usize)))
  answered : alloc.vec.Vec Bool
  disclosures : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  found : plan.Finding

/-- [moulin_majority_full::replay::Replayed]
    Source: 'moulin/majority-full/src/replay.rs' -/
@[discriminant isize]
inductive replay.Replayed where
| Met : alloc.vec.Vec Std.U8 → replay.Replayed
| Differs : replay.Replayed
| Ended : replay.Replayed

/-- [moulin_majority_full::replay::Waiting]
    Source: 'moulin/majority-full/src/replay.rs' -/
structure replay.Waiting where
  steps : coordinator.channel.Replay
  «private» : alloc.vec.Vec Std.U8

/-- [moulin_majority_full::replay::InTurn]
    Source: 'moulin/majority-full/src/replay.rs' -/
@[reducible]
def _root_.moulin_majority_full.replay.InTurn := Unit

/-- [moulin_majority_full::replay::First]
    Source: 'moulin/majority-full/src/replay.rs' -/
structure replay.First where
  round : Std.Usize
  places : alloc.vec.Vec Std.Usize

/-- Trait declaration: [moulin_majority_full::replay::Sides]
    Source: 'moulin/majority-full/src/replay.rs' -/
structure replay.Sides (Self : Type) where
  follow : Self → replay.Inquiry → alloc.vec.Vec (Option replay.Waiting) →
    Result (alloc.vec.Vec Std.Usize)

end moulin_majority_full
