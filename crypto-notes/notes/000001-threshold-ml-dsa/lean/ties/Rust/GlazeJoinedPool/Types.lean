-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeJoined.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::place::Placement]
    Source: 'glaze/joined/src/place.rs' -/
structure place.Placement where
  coins : Std.Usize
  chain : Std.Usize
  index : Std.Usize
  shape : Array (Array Std.Usize 3#usize) 5#usize
  first : Array Std.Usize 5#usize
  layout : moulin_mpc.layout.Layout

/-- [glaze_joined::gates::Gates]
    Source: 'glaze/joined/src/gates.rs' -/
structure gates.Gates where
  place : glaze_joined.place.Placement
  far : Std.U64
  stage : Std.Usize
  coefficients : alloc.vec.Vec moulin_core.field.Fp
  inverses : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)
  stored : alloc.vec.Vec moulin_mpc.program.Stored
  next_bit : Option Std.Usize
  chain : moulin_mpc.program.Wires
  pairs : alloc.vec.Vec (moulin_mpc.program.Wires × moulin_mpc.program.Stored)
  triple : moulin_mpc.program.Wires
  level : alloc.vec.Vec moulin_mpc.program.Wires
  e : moulin_mpc.program.Wires

/-- [glaze_joined::place::Sign]
    Source: 'glaze/joined/src/place.rs' -/
@[discriminant isize]
inductive place.Sign where
| Chain : Std.Usize → place.Sign
| Index : Std.Usize → place.Sign

/-- [glaze_joined::listing::Setting]
    Source: 'glaze/joined/src/listing.rs' -/
structure listing.Setting where
  set : alloc.vec.Vec Std.Usize
  group : Array Std.U8 64#usize
  «name» : Array Std.U8 65#usize
  blocks : Std.Usize
  per_block : Std.Usize
  threshold : Std.Usize
  layout : form.Layout
  secret : Std.Usize
  tossed : Bool

/-- [glaze_joined::listing::Turn]
    Source: 'glaze/joined/src/listing.rs' -/
@[discriminant isize]
inductive listing.Turn where
| Roots : listing.Turn
| Early : listing.Turn
| Seed : listing.Turn
| List : listing.Turn
| Toss : listing.Turn
| Link : listing.Turn
| Settle : listing.Turn
| Ready : listing.Turn
| Over : listing.Turn

/-- [glaze_joined::listing::Lister]
    Source: 'glaze/joined/src/listing.rs' -/
structure listing.Lister where
  setting : listing.Setting
  place : Std.Usize
  turn : listing.Turn
  kappa : Array Std.I32 128#usize
  coins : Array Std.U8 64#usize
  secret : alloc.vec.Vec Std.U8
  key_seed : Array Std.U8 32#usize
  early : Array Std.U8 32#usize
  roots : alloc.vec.Vec Std.U8
  entry : alloc.vec.Vec Std.U8
  list : alloc.vec.Vec Std.U8
  digest : Array Std.U8 64#usize
  pool : glaze_joined.pool.Ready

/-- [glaze_joined::listing::{glaze_joined::listing::Lister}::link::{closure}]
    Source: 'glaze/joined/src/listing.rs' -/
@[reducible]
def _root_.glaze_joined.listing.Lister.link.closure := Unit

/-- [glaze_joined::pool::Family]
    Source: 'glaze/joined/src/pool.rs' -/
@[discriminant isize]
inductive pool.Family where
| Kinds : pool.Family
| Squares : pool.Family
| Tree : pool.Family

/-- [glaze_joined::pool::Plan]
    Source: 'glaze/joined/src/pool.rs' -/
@[discriminant isize]
inductive pool.Plan where
| Kinds : place.Placement → pool.Plan
| Squares : slots.Slots → pool.Plan

/-- [glaze_joined::pool::Steps]
    Source: 'glaze/joined/src/pool.rs' -/
@[discriminant isize]
inductive pool.Steps where
| Kinds : gates.Gates → pool.Steps
| Squares : squares.Squares → pool.Steps

/-- [glaze_joined::pool::Request]
    Source: 'glaze/joined/src/pool.rs' -/
structure pool.Request where
  setting : listing.Setting
  chain : Std.Usize
  far : Std.U64
  comb : Std.Usize
  signers : Std.Usize
  parties : Std.Usize
  form : glaze_joined.form.Form
  family : pool.Family

/-- [glaze_joined::pool::Phase]
    Source: 'glaze/joined/src/pool.rs' -/
@[discriminant isize]
inductive pool.Phase where
| Engine : Std.Usize → pool.Phase
| Program : pool.Phase
| Roots : pool.Phase
| Early : pool.Phase
| List : pool.Phase
| Toss : pool.Phase
| Link : pool.Phase
| Check : Std.Usize → pool.Phase

/-- [glaze_joined::pool::Own]
    Source: 'glaze/joined/src/pool.rs' -/
structure pool.Own where
  pairs : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  lister : listing.Lister

/-- [glaze_joined::pool::Pool]
    Source: 'glaze/joined/src/pool.rs' -/
structure pool.Pool (E : Type) where
  channel : moulin_mpc.channel.Channel
  coins : moulin_mpc.coins.Coins
  prep : moulin_mpc.prep.Prep E
  gates : pool.Steps
  phase : pool.Phase
  setting : listing.Setting
  own : Option pool.Own

end glaze_joined
