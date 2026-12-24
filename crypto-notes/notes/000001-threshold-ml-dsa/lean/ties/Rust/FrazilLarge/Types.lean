-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.SeedEngine.Funs
import Rust.MoulinCore.Funs
import Rust.Frazil.Funs
import Rust.LargeEngine.Funs
import Rust.LargeEngineKeys.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::profile::Profile]
    Source: 'frazil-large/src/profile.rs' -/
structure profile.Profile where
  t : Std.Usize
  terms : large_engine.points.Terms
  panels : Array Std.Usize 2#usize
  digits : Std.Usize
  chain : Bool
  groups : Bool
  absent : Bool
  few : Bool

/-- [frazil_large::commit::Weights]
    Source: 'frazil-large/src/commit.rs' -/
structure commit.Weights where
  ring : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize))
  residues : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize))

/-- [frazil_large::items::Nonces]
    Source: 'frazil-large/src/items.rs' -/
structure items.Nonces where
  fold : Std.Usize
  x : large_engine.base.Planes large_engine.base.Small Std.U32
  u : large_engine.base.Planes large_engine.base.Small Std.U32
  mu : large_engine.base.Planes large_engine.base.Q Std.U32
  whole : large_engine.base.Planes large_engine.base.Bit Std.U64

/-- [frazil_large::key::Vectors]
    Source: 'frazil-large/src/key.rs' -/
structure key.Vectors where
  ring : large_engine.base.Planes large_engine.base.Small Std.U32
  gamma : large_engine.base.Planes large_engine.base.Wide Std.U64
  turns : large_engine.base.Planes large_engine.base.Q Std.U32

/-- [frazil_large::key::Group]
    Source: 'frazil-large/src/key.rs' -/
structure key.Group where
  profile : frazil_large.profile.Profile
  setup : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  t : Array (Array Std.U32 256#usize) 6#usize
  a : mldsa.ring.Matrix
  tr : Array Std.U8 64#usize

/-- [frazil_large::key::Share]
    Source: 'frazil-large/src/key.rs' -/
structure key.Share where
  group : key.Group
  me : Std.Usize
  own : Array Std.U8 32#usize
  vectors : key.Vectors
  keys : Array Std.U8 64#usize

/-- [frazil_large::view::Name]
    Source: 'frazil-large/src/view.rs' -/
structure view.Name where
  batch : Array Std.U8 64#usize
  index : Std.Usize

/-- [frazil_large::items::Order]
    Source: 'frazil-large/src/items.rs' -/
structure items.Order where
  kits : Bool
  count : Std.Usize
  short : Bool

/-- [frazil_large::items::Seat]
    Source: 'frazil-large/src/items.rs' -/
structure items.Seat where
  profile : frazil_large.profile.Profile
  load : Array Std.U8 64#usize

/-- [frazil_large::items::Kits]
    Source: 'frazil-large/src/items.rs' -/
structure items.Kits where
  rho : large_engine.base.Planes large_engine.base.Wide Std.U64
  cover : large_engine.base.Planes large_engine.base.Wide Std.U64
  bits : large_engine.base.Planes large_engine.base.Bit Std.U64

/-- [frazil_large::items::Items]
    Source: 'frazil-large/src/items.rs' -/
@[discriminant isize]
inductive items.Items where
| Nonces : items.Nonces → items.Items
| Kits : items.Kits → items.Items
| Load :
  large_engine.base.Planes large_engine.base.Small Std.U32 →
  large_engine.base.Planes large_engine.base.Q Std.U32 →
  items.Items

/-- [frazil_large::items::Made]
    Source: 'frazil-large/src/items.rs' -/
structure items.Made where
  order : frazil_large.items.Order
  seat : frazil_large.items.Seat
  digest : Array Std.U8 64#usize
  items : frazil_large.items.Items

/-- [frazil_large::stock::Load]
    Source: 'frazil-large/src/stock.rs' -/
structure stock.Load where
  digest : Array Std.U8 64#usize
  profile : frazil_large.profile.Profile
  ring : large_engine.base.Planes large_engine.base.Small Std.U32
  turns : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [frazil_large::list::Signer]
    Source: 'frazil-large/src/list.rs' -/
structure list.Signer where
  share : key.Share
  keys : large_engine.keys.Keys
  layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  table : moulin_core.pick.OffsetTable
  readers : Array (Array Std.U64 8#usize) 5#usize
  loads : alloc.vec.Vec stock.Load
  without : (Std.U64 × Std.U64)

/-- [frazil_large::stock::Kit]
    Source: 'frazil-large/src/stock.rs' -/
structure stock.Kit where
  rho : Array Std.U64 8#usize
  lane : Std.Usize
  cover : Array Std.U64 8#usize
  bits : Array Std.U64 16#usize

/-- [frazil_large::stock::Attempt]
    Source: 'frazil-large/src/stock.rs' -/
structure stock.Attempt where
  u : alloc.vec.Vec Std.U32
  mu : alloc.vec.Vec Std.U32
  blinds : alloc.vec.Vec seed_engine.k.K
  w : alloc.vec.Vec Std.U16
  d : Array Std.U8 64#usize
  load : Array Std.U8 64#usize

/-- [frazil_large::list::Position]
    Source: 'frazil-large/src/list.rs' -/
structure list.Position where
  names : Array view.Name 2#usize
  attempt : stock.Attempt
  kit : stock.Kit

/-- [frazil_large::view::Picked]
    Source: 'frazil-large/src/view.rs' -/
structure view.Picked where
  shift : alloc.vec.Vec Std.U32
  pick : moulin_core.pick.Pick

/-- [frazil_large::list::List]
    Source: 'frazil-large/src/list.rs' -/
structure list.List where
  «name» : view.Name
  coin : zeroize.Zeroizing seed_engine.k.K
  positions : alloc.vec.Vec list.Position
  signers : alloc.vec.Vec Std.Usize
  rank : Std.Usize
  weight : seed_engine.k.K
  mu : Array Std.U8 64#usize
  d : Array Std.U8 64#usize
  picks : alloc.vec.Vec view.Picked
  points : alloc.vec.Vec Std.U8
  told : alloc.vec.Vec Std.U8
  chain : Array Std.U8 64#usize
  wrap : Array Std.U8 32#usize
  keys : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [frazil_large::stock::Held]
    Source: 'frazil-large/src/stock.rs' -/
structure stock.Held where
  digest : Array Std.U8 64#usize
  attempts : alloc.vec.Vec (Option stock.Attempt)
  coins : alloc.vec.Vec (Option (zeroize.Zeroizing seed_engine.k.K))
  kits : alloc.vec.Vec (Option stock.Kit)

/-- [frazil_large::stock::Stock]
    Source: 'frazil-large/src/stock.rs' -/
@[reducible]
def _root_.frazil_large.stock.Stock := alloc.vec.Vec stock.Held

end frazil_large
