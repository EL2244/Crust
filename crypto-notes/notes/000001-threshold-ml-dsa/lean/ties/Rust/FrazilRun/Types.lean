-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Frazil.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
import Rust.SeedEngineDraw.Funs
import Rust.SeedEngineFirm.Funs
import Rust.SeedEngineSpot.Funs
import Rust.SeedEngineCheck.Funs
import Rust.SeedEngineLink.Funs
import Rust.SeedEngineSlots.Funs
import Rust.SeedEngineRun.Funs
import Rust.SeedEngineProgram.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : frazil.Ext]

/-- [frazil::batch::Builder]
    Source: 'frazil/src/batch.rs' -/
structure batch.Builder where
  program : seed_engine.program.Program
  all : Std.U32
  fixed : Bool
  opened : alloc.vec.Vec seed_engine.program.Public

/-- [frazil::batch::levers::Added]
    Source: 'frazil/src/batch/levers.rs' -/
structure batch.levers.Added where
  pieces : alloc.vec.Vec seed_engine.program.Wire
  shown : alloc.vec.Vec seed_engine.program.Public

/-- [frazil::batch::Lift]
    Source: 'frazil/src/batch.rs' -/
structure batch.Lift where
  drawn : seed_engine.program.Wire
  square : Option seed_engine.program.Public
  kept : Option seed_engine.program.Public

/-- [frazil::batch::Nonces]
    Source: 'frazil/src/batch.rs' -/
structure batch.Nonces where
  lifts : Array (alloc.vec.Vec batch.Lift) 2#usize
  x : seed_engine.program.Wire
  key : seed_engine.program.Wire
  minus : seed_engine.program.Wire
  shown : seed_engine.program.Public
  added : Array batch.levers.Added 2#usize

/-- [frazil::batch::Kits]
    Source: 'frazil/src/batch.rs' -/
structure batch.Kits where
  circle : alloc.vec.Vec batch.Lift
  low : alloc.vec.Vec batch.Lift
  covered : seed_engine.program.Wire
  shown : seed_engine.program.Public
  verdicts : alloc.vec.Vec seed_engine.program.Wire
  opened : alloc.vec.Vec seed_engine.program.Public

/-- [frazil::batch::Layout]
    Source: 'frazil/src/batch.rs' -/
structure batch.Layout where
  nonces : alloc.vec.Vec batch.Nonces
  kits : alloc.vec.Vec batch.Kits
  gammas : alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)

/-- [frazil::batch::Batch]
    Source: 'frazil/src/batch.rs' -/
structure batch.Batch where
  run : seed_engine.run.Run
  layout : batch.Layout
  order : items.Order
  drawn : draw.Drawn
  x : zeroize.Zeroizing (alloc.vec.Vec (Array (alloc.vec.Vec Std.U64) 2#usize))
  verdicts : zeroize.Zeroizing (alloc.vec.Vec (Array (Array Std.U128 8#usize)
    2#usize))
  without : Std.U64

/-- [frazil::coordinator::Run]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Run where
  coin : view.Name
  positions : alloc.vec.Vec (view.Name × view.Name)
  first : Array Std.U8 64#usize
  d : Array Std.U8 64#usize
  shown : alloc.vec.Vec Std.U8
  chains : alloc.vec.Vec (Array Std.U8 64#usize)
  picks : alloc.vec.Vec view.Picked
  named : Std.Usize
  asked : Std.Usize
  opened : Std.Usize
  sealed : (Bool × Bool)
  index : Bool
  zeros : Std.Usize
  due : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [frazil::coordinator::Parts]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Parts where
  bodies : Std.Usize
  masks : Std.Usize
  keys : Std.Usize
  keepers : Std.Usize
  first : Std.Usize

/-- [frazil::coordinator::Kept]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Kept where
  e : alloc.vec.Vec Std.U32
  w : alloc.vec.Vec Std.U16
  d : Array Std.U8 64#usize
  left : Option garble.Left

/-- [frazil::coordinator::Stored]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Stored where
  digest : Array Std.U8 64#usize
  attempts : alloc.vec.Vec (Option coordinator.Kept)
  «open» : Std.Usize

/-- [frazil::coordinator::Counts]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Counts where
  lists : Std.U64
  masked : Std.U64
  bodies : Std.U64
  tested : Std.U64
  passed : Std.U64
  spent : Array Std.U64 3#usize

/-- [frazil::coordinator::Schedule]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Schedule where
  width : Std.Usize
  ahead : Std.Usize
  length : Std.Usize
  least : Std.Usize

/-- [frazil::coordinator::Coordinator]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : key.Group
  terms : seed_engine.keys.Terms
  table : moulin_core.pick.OffsetTable
  verifier : mldsa.verify.PublicKey
  schedule : coordinator.Schedule
  counts : coordinator.Counts
  batches : alloc.vec.Vec coordinator.Stored
  free : Array (alloc.vec.Vec view.Name) 3#usize
  owed : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  work : Option (seed_engine.relay.Relay × items.Order)
  turn : Std.Usize
  task : Option (Std.U32 × (Array Std.U8 64#usize))
  run : Option coordinator.Run
  held : alloc.vec.Vec Std.U8
  without : Std.U64
  index : Bool

/-- [frazil::coordinator::Passed]
    Source: 'frazil/src/coordinator.rs' -/
structure coordinator.Passed where
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  signature : Option (alloc.vec.Vec Std.U8)

/-- [frazil::coordinator::Read]
    Source: 'frazil/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Read where
| Reply : alloc.vec.Vec Std.U8 → coordinator.Read
| Passed : coordinator.Passed → coordinator.Read
| Due : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Read
| Rest : Option (alloc.vec.Vec Std.U8) → coordinator.Read

/-- [frazil::coordinator::Turn]
    Source: 'frazil/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn where
| List : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn
| Step : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn
| Signed : alloc.vec.Vec Std.U8 → coordinator.Turn
| Empty : coordinator.Turn

/-- [frazil::fixed::Layout]
    Source: 'frazil/src/fixed.rs' -/
structure fixed.Layout where
  key : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)
  gamma : Option (seed_engine.program.Wire × seed_engine.program.Public)

/-- [frazil::fixed::Masks]
    Source: 'frazil/src/fixed.rs' -/
structure fixed.Masks where
  long : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  large : zeroize.Zeroizing (alloc.vec.Vec Std.U128)

/-- [frazil::fixed::Mover]
    Source: 'frazil/src/fixed.rs' -/
structure fixed.Mover where
  layout : fixed.Layout
  names : fixed.Names
  bound : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  waiting : Option (seed_engine.name.Salt × seed_engine.program.Plan)
  run : Option seed_engine.run.Run
  masks : Option fixed.Masks
  without : Std.U64

/-- [frazil::fixed::Host]
    Source: 'frazil/src/fixed.rs' -/
structure fixed.Host where
  group : key.Group
  names : fixed.Names
  plan : Option seed_engine.program.Plan
  relay : Option seed_engine.relay.Relay

/-- [frazil::keygen::Layout]
    Source: 'frazil/src/keygen.rs' -/
structure keygen.Layout where
  trits : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)
  bits : (seed_engine.program.Wire × seed_engine.program.Public)
  moved : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)
  gamma : ((Array seed_engine.program.Wire 3#usize) × seed_engine.program.Wire)
  spread : ((Array seed_engine.program.Wire 2#usize) ×
    seed_engine.program.Wire)
  picks : alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Wire)
  picked : ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Public)
  masked : (seed_engine.program.Wire × seed_engine.program.Public)
  tests : alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Wire)
  verdict : ((Array seed_engine.program.Wire 2#usize) ×
    seed_engine.program.Public)
  rho : seed_engine.program.Public
  t : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)

/-- [frazil::keygen::Work]
    Source: 'frazil/src/keygen.rs' -/
structure keygen.Work where
  masks : keygen.moved.Masks
  bits : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  tree : keygen.tree.Tree

/-- [frazil::keygen::Keygen]
    Source: 'frazil/src/keygen.rs' -/
structure keygen.Keygen where
  profile : frazil.profile.Profile
  layout : keygen.Layout
  caps : Array Std.U64 2#usize
  keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  waiting : Option (seed_engine.name.Salt × seed_engine.program.Plan)
  run : Option seed_engine.run.Run
  work : Option keygen.Work

/-- [frazil::keygen::Host]
    Source: 'frazil/src/keygen.rs' -/
structure keygen.Host where
  profile : frazil.profile.Profile
  terms : seed_engine.keys.Terms
  setup : Array Std.U8 64#usize
  layout : keygen.Layout
  plan : Option seed_engine.program.Plan
  relay : Option seed_engine.relay.Relay

/-- [frazil::party::Party]
    Source: 'frazil/src/party.rs' -/
structure party.Party where
  signer : list.Signer
  salt : Option seed_engine.name.Salt
  drawn : alloc.vec.Vec Std.U8
  work : Option batch.Batch
  stock : frazil.stock.Stock
  lists : alloc.vec.Vec list.List
  used : Std.U64
  named : Std.U32
  admitted : alloc.vec.Vec Std.U32

/-- [frazil::party::Approval]
    Source: 'frazil/src/party.rs' -/
structure party.Approval where
  key : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))
  signers : Std.U32
  mu : Array Std.U8 64#usize

/-- [frazil::party::Announcement]
    Source: 'frazil/src/party.rs' -/
@[reducible]
def _root_.frazil.party.Announcement := party.Approval

end frazil
