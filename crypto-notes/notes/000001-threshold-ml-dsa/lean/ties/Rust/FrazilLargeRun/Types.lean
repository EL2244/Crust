-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.FrazilLarge.Funs
import Rust.LargeEngineKeys.Funs
import Rust.LargeEngineSupply.Funs
import Rust.LargeEngineRing.Funs
import Rust.LargeEngineCheck.Funs
import Rust.LargeEngineRun.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::batch::Builder]
    Source: 'frazil-large/src/batch.rs' -/
@[reducible]
def _root_.frazil_large.batch.Builder := large_engine.program.Program

/-- [frazil_large::batch::Batch]
    Source: 'frazil-large/src/batch.rs' -/
structure batch.Batch where
  run : large_engine.run.Run
  keys : large_engine.keys.Keys
  seat : items.Seat
  wires : alloc.vec.Vec large_engine.program.Wire
  order : items.Order

/-- [frazil_large::coordinator::Turn]
    Source: 'frazil-large/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn where
| List : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn
| Step : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn
| Signed : alloc.vec.Vec Std.U8 → coordinator.Turn
| Empty : Bool → coordinator.Turn

/-- [frazil_large::coordinator::Counts]
    Source: 'frazil-large/src/coordinator.rs' -/
structure coordinator.Counts where
  lists : Std.U64
  bodies : Std.U64
  spent : Array Std.U64 2#usize
  tested : Std.U64
  passed : Std.U64

/-- [frazil_large::coordinator::Kept]
    Source: 'frazil-large/src/coordinator.rs' -/
structure coordinator.Kept where
  e : alloc.vec.Vec Std.U32
  w : alloc.vec.Vec Std.U16
  d : Array Std.U8 64#usize
  slots : Std.Usize

/-- [frazil_large::coordinator::Run]
    Source: 'frazil-large/src/coordinator.rs' -/
structure coordinator.Run where
  coin : view.Name
  positions : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name)
  d : Array Std.U8 64#usize
  picks : alloc.vec.Vec view.Picked
  chains : alloc.vec.Vec (Array Std.U8 64#usize)
  opened : Std.Usize
  asked : Std.Usize

/-- [frazil_large::coordinator::Coordinator]
    Source: 'frazil-large/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : key.Group
  table : moulin_core.pick.OffsetTable
  verifier : mldsa.verify.PublicKey
  counts : coordinator.Counts
  schedule : (Std.Usize × Std.Usize)
  attempts : alloc.vec.Vec (view.Name × coordinator.Kept)
  coins : alloc.vec.Vec view.Name
  kits : alloc.vec.Vec view.Name
  owed : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  taken : alloc.vec.Vec (Array Std.U8 64#usize)
  next : profile.Profile
  seats : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat)
  loads : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile)
  work : Option (large_engine.relay.Relay × items.Order × items.Seat)
  task : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize))
  run : Option coordinator.Run
  without : Std.U64

/-- [frazil_large::keygen::First]
    Source: 'frazil-large/src/keygen.rs' -/
structure keygen.First where
  packed : large_engine.program.Wire
  equal : large_engine.program.Wire
  stored : large_engine.program.Wire
  gamma : large_engine.program.Wire
  spread : large_engine.program.Wire
  rho : large_engine.program.Wire
  bits : alloc.vec.Vec large_engine.program.Wire
  masks : alloc.vec.Vec large_engine.program.Wire
  seed : large_engine.program.Wire

/-- [frazil_large::keygen::Kept]
    Source: 'frazil-large/src/keygen.rs' -/
structure keygen.Kept where
  equal : large_engine.base.Planes large_engine.base.Wide Std.U64
  stored : large_engine.base.Planes large_engine.base.Wide Std.U64
  gamma : large_engine.base.Planes large_engine.base.Wide Std.U64
  bits : large_engine.base.Planes large_engine.base.Bit Std.U64
  masks : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q Std.U32)
  tests : large_engine.base.Planes large_engine.base.Wide Std.U64
  seed : large_engine.base.Planes large_engine.base.Bit Std.U64
  key : large_engine.base.Planes large_engine.base.Q Std.U32
  turns : large_engine.base.Planes large_engine.base.Q Std.U32

/-- [frazil_large::keygen::Stage]
    Source: 'frazil-large/src/keygen.rs' -/
@[discriminant isize]
inductive keygen.Stage where
| Salted : large_engine.keys.Salt → keygen.Stage
| First : large_engine.run.Run → keygen.First → keygen.Stage
| Opened : large_engine.keys.Salt → keygen.Stage
| Second :
  large_engine.run.Run →
  Array large_engine.program.Wire 3#usize →
  keygen.Stage
| Listed : Std.Usize → keygen.Stage
| Ended : keygen.Stage

/-- [frazil_large::keygen::Keygen]
    Source: 'frazil-large/src/keygen.rs' -/
structure keygen.Keygen where
  profile : frazil_large.profile.Profile
  caps : Array Std.U64 2#usize
  without : Std.U64
  keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  stage : keygen.Stage
  kept : Option keygen.Kept
  view : Array Std.U8 64#usize
  own : alloc.vec.Vec large_engine.base.Data
  shown : Array Std.U64 2#usize
  rho : Array Std.U8 32#usize

/-- [frazil_large::keygen::Host]
    Source: 'frazil-large/src/keygen.rs' -/
structure keygen.Host where
  profile : frazil_large.profile.Profile
  setup : Array Std.U8 64#usize
  relay : Option large_engine.relay.Relay
  number : Std.Usize
  view : Array Std.U8 64#usize
  rho : Array Std.U8 32#usize
  group : Option key.Group

/-- [frazil_large::party::Approval]
    Source: 'frazil-large/src/party.rs' -/
structure party.Approval where
  key : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))
  set : alloc.vec.Vec Std.U8
  mu : Array Std.U8 64#usize

/-- [frazil_large::party::Party]
    Source: 'frazil-large/src/party.rs' -/
structure party.Party where
  signer : list.Signer
  salt : Option large_engine.keys.Salt
  drawn : Array Std.U8 64#usize
  seen : zeroize.Zeroizing (Array Std.U8 64#usize)
  work : Option batch.Batch
  stock : frazil_large.stock.Stock
  lists : alloc.vec.Vec list.List
  used : Std.U64

end frazil_large
