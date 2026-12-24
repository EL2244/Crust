-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.PackedDeal
import Rust.MoulinMajorityFull.Types.PackedGiven
import Rust.MoulinMajorityFull.Types.PackedReveal
import Rust.MoulinMajorityFull.Types.Quorum
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::wire::Writer]
    Source: 'moulin/majority-full/src/wire.rs' -/
structure wire.Writer where
  pending : Std.U128
  held : Std.U32
  «over» : Std.U128

/-- [moulin_majority_full::wire::Vector]
    Source: 'moulin/majority-full/src/wire.rs' -/
structure wire.Vector where
  count : Std.Usize
  bits : Std.U32
  modulus : Std.U64

/-- [moulin_majority_full::wire::Name]
    Source: 'moulin/majority-full/src/wire.rs' -/
@[discriminant u8]
inductive wire.Name where
| Dealt : wire.Name
| Gate : wire.Name
| Committed : wire.Name
| Omega : wire.Name
| Tz : wire.Name
| T : wire.Name
| Stored : wire.Name
| Load : wire.Name
| Loaded : wire.Name
| Coin : wire.Name
| Rows : wire.Name
| Signing : wire.Name
| W : wire.Name
| WListed : wire.Name
| Gv : wire.Name
| Acc : wire.Name
| Held : wire.Name

/-- [moulin_majority_full::packed::routes::Packing]
    Source: 'moulin/majority-full/src/packed/routes.rs' -/
structure packed.routes.Packing where
  sent : alloc.vec.Vec (alloc.vec.Vec wire.Vector)
  «private» : alloc.vec.Vec (alloc.vec.Vec wire.Vector)
  common : alloc.vec.Vec wire.Vector
  k : Std.Usize
  deals : Option (alloc.sync.Arc packed.deal.PackedDeals)
  reveals : alloc.vec.Vec packed.reveal.Reveal
  gives : Option (alloc.sync.Arc packed.given.Gives)

/-- [moulin_majority_full::wire::Field]
    Source: 'moulin/majority-full/src/wire.rs' -/
structure wire.Field where
  kind : Std.U32
  «name» : wire.Name
  _fill : Std.U8
  entry : alloc.vec.Vec wire.Vector
  other_entry : alloc.vec.Vec wire.Vector
  «from» : quorum.Side
  «to» : quorum.Side
  packing : alloc.sync.Arc packed.routes.Packing
  named : alloc.vec.Vec Std.U8

/-- [moulin_majority_full::wire::Route]
    Source: 'moulin/majority-full/src/wire.rs' -/
@[discriminant isize]
inductive wire.Route where
| Listed : wire.Route
| Summed : wire.Route
| Echo : wire.Name → wire.Route
| Direct : wire.Route
| Dealt : wire.Route
| Told : wire.Route
| Kept : wire.Route
| Added : wire.Route
| Spread : wire.Name → wire.Route
| Pack : wire.Route
| Give : wire.Route

/-- [moulin_majority_full::wire::Reader]
    Source: 'moulin/majority-full/src/wire.rs' -/
structure wire.Reader where
  pending : Std.U128
  held : Std.U32
  «at» : Std.Usize
  start : Std.Usize

end moulin_majority_full
