-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::link::received::Received]
    Source: 'moulin/majority-full/src/link/received.rs' -/
structure link.received.Received where
  fields : alloc.vec.Vec wire.Field
  reply : link.Reply
  held : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  place : Std.Usize
  quorum : alloc.sync.Arc moulin_majority_full.quorum.Quorum

end moulin_majority_full
