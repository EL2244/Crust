-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::link::Pad]
    Source: 'moulin/majority-full/src/link.rs' -/
@[discriminant isize]
inductive link.Pad where
| Run : Array Std.U8 2#usize → link.Pad
| Pair : Array Std.U8 8#usize → link.Pad

/-- [moulin_majority_full::link::Link]
    Source: 'moulin/majority-full/src/link.rs' -/
structure link.Link where
  line : link.line.Line
  quorum : alloc.sync.Arc moulin_majority_full.quorum.Quorum
  place : Std.Usize
  keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8))
  rid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize
  round : Std.Usize
  run_keys : secret.Secret (alloc.vec.Vec Std.U8)
  seeds : secret.Secret (alloc.vec.Vec Std.U8)
  mode : Std.U64
  passed : Std.U64
  deals : Option (alloc.sync.Arc packed.deal.PackedDeals)

/-- [moulin_majority_full::link::Reply]
    Source: 'moulin/majority-full/src/link.rs' -/
structure link.Reply where
  common : alloc.sync.Arc (alloc.vec.Vec Std.U8)
  «private» : alloc.vec.Vec Std.U8
  round : Std.Usize

/-- [moulin_majority_full::link::Base]
    Source: 'moulin/majority-full/src/link.rs' -/
structure link.Base where
  quorum : alloc.sync.Arc moulin_majority_full.quorum.Quorum
  place : Std.Usize
  keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec Std.U8))
  rid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize

end moulin_majority_full
