-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkReceived
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.Program
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait declaration: [moulin_majority_full::prep::Running]
    Source: 'moulin/majority-full/src/prep.rs' -/
structure prep.Running (Self : Type) where
  rid : Self → Result (Array Std.U8 64#usize)
  quorum : Self → Result (alloc.sync.Arc moulin_majority_full.quorum.Quorum)
  noted : Self → Std.U32 → core.result.Result Unit End → Result
    ((core.result.Result Unit End) × Self)
  link : Self → Result (Option moulin_majority_full.link.Link)
  shared_deals : Self → Result (Option (alloc.sync.Arc
    packed.deal.PackedDeals))
  revealed : Self → program.Program → Result (alloc.vec.Vec Std.U8)
  carry : Self → alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec
    Std.U8) → Result ((core.result.Result moulin_majority_full.link.received.Received End) × Self)

end moulin_majority_full
