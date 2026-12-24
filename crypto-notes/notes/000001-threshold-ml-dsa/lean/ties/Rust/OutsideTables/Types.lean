-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.SeedEngine.Funs
import Rust.MoulinCore.Funs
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
import Rust.FrazilRun.Funs
import Rust.FrazilParts.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

/-- [outside_tables::order::Order]
    Source: 'outside-tables/src/order.rs' -/
structure order.Order where
  counts : Array Std.Usize 3#usize
  short : Bool
  turn : Std.Usize
  signers : Std.U64

/-- [outside_tables::forms::Both]
    Source: 'outside-tables/src/forms.rs' -/
structure forms.Both where
  p : alloc.vec.Vec Std.U64
  k : alloc.vec.Vec seed_engine.k.K

/-- [outside_tables::batch::Made]
    Source: 'outside-tables/src/batch.rs' -/
structure batch.Made where
  order : outside_tables.order.Order
  rid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize
  x : alloc.vec.Vec (Array (alloc.vec.Vec Std.U64) 2#usize)
  u : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  wires : alloc.vec.Vec forms.Both
  bits : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [outside_tables::draw::Drawn]
    Source: 'outside-tables/src/draw.rs' -/
structure draw.Drawn where
  r : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  u : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  wires : alloc.vec.Vec forms.Both
  scaled : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [outside_tables::batch::Batch]
    Source: 'outside-tables/src/batch.rs' -/
structure batch.Batch where
  run : seed_engine.run.Run
  layout : frazil.batch.Layout
  order : outside_tables.order.Order
  drawn : draw.Drawn
  x : zeroize.Zeroizing (alloc.vec.Vec (Array (alloc.vec.Vec Std.U64) 2#usize))
  without : Std.U64

/-- [outside_tables::profile::Profile]
    Source: 'outside-tables/src/profile.rs' -/
structure profile.Profile where
  m : Std.Usize
  h : Std.Usize
  n : Std.Usize
  t : Std.Usize
  inner : frazil.profile.Profile
  makers : Array Std.Usize 2#usize
  digits : Std.Usize

/-- [outside_tables::key::Record]
    Source: 'outside-tables/src/key.rs' -/
structure key.Record where
  profile : outside_tables.profile.Profile
  group : frazil.key.Group
  tie : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  «name» : Array Std.U8 64#usize

/-- [outside_tables::key::Share]
    Source: 'outside-tables/src/key.rs' -/
structure key.Share where
  record : key.Record
  me : Std.Usize
  own : Array Std.U8 32#usize
  s1 : alloc.vec.Vec Std.U32
  ring : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  gamma : alloc.vec.Vec Std.U64
  locks : alloc.vec.Vec forms.Both
  bound : Array Std.U8 64#usize

/-- [outside_tables::draw::Over]
    Source: 'outside-tables/src/draw.rs' -/
structure draw.Over where
  half : Std.Usize
  p : Array (alloc.vec.Vec Std.U64) 2#usize
  e : frazil.sources.OverE

/-- [outside_tables::draw::Task]
    Source: 'outside-tables/src/draw.rs' -/
structure draw.Task where
  pieces : seed_engine.pieces.Pieces
  «over» : alloc.vec.Vec draw.Over
  big : frazil.draw.Modulus
  e : seed_engine.small.Small
  n : Std.Usize
  strings : Std.Usize
  each : Std.Usize
  weights : Array Std.U64 256#usize
  x : Array Std.U32 256#usize

/-- [outside_tables::draw::Sums]
    Source: 'outside-tables/src/draw.rs' -/
structure draw.Sums where
  p : alloc.vec.Vec Std.U128
  k : alloc.vec.Vec Std.U64

/-- [outside_tables::draw::Slot]
    Source: 'outside-tables/src/draw.rs' -/
structure draw.Slot where
  ring : frazil.draw.OverRing
  here : Std.Usize
  runs : alloc.vec.Vec (Std.Usize × Std.Usize)
  planes : alloc.vec.Vec Std.U32
  long : alloc.vec.Vec Std.U128
  sums : alloc.vec.Vec draw.Sums
  scaled : alloc.vec.Vec Std.U32
  words : alloc.vec.Vec Std.U64

/-- [outside_tables::coordinator::Schedule]
    Source: 'outside-tables/src/coordinator.rs' -/
structure coordinator.Schedule where
  width : Std.Usize
  early : Bool
  length : Std.Usize
  least : Std.Usize

/-- [outside_tables::coordinator::Turn]
    Source: 'outside-tables/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn where
| List : alloc.vec.Vec Std.U8 → coordinator.Turn
| Step : alloc.vec.Vec Std.U8 → coordinator.Turn
| Signed : alloc.vec.Vec Std.U8 → coordinator.Turn
| Empty : coordinator.Turn

/-- [outside_tables::coordinator::Counts]
    Source: 'outside-tables/src/coordinator.rs' -/
structure coordinator.Counts where
  lists : Std.U64
  masked : Std.U64
  tested : Std.U64
  passed : Std.U64
  spent : Array Std.U64 3#usize

/-- [outside_tables::hand::Kept]
    Source: 'outside-tables/src/hand.rs' -/
structure hand.Kept where
  y : alloc.vec.Vec Std.U32
  w : alloc.vec.Vec Std.U16
  u : Array (alloc.vec.Vec Std.U64) 2#usize
  wraps : forms.Both
  shown : alloc.vec.Vec Std.U8

/-- [outside_tables::hand::Handed]
    Source: 'outside-tables/src/hand.rs' -/
structure hand.Handed where
  attempts : alloc.vec.Vec hand.Kept
  kits : alloc.vec.Vec (Array forms.Both 2#usize)
  coins : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  macs : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [outside_tables::coordinator::Batch]
    Source: 'outside-tables/src/coordinator.rs' -/
structure coordinator.Batch where
  rid : Array Std.U8 64#usize
  order : outside_tables.order.Order
  handed : hand.Handed
  left : Std.Usize

/-- [outside_tables::view::Name]
    Source: 'outside-tables/src/view.rs' -/
structure view.Name where
  rid : Array Std.U8 64#usize
  kind : Std.U8
  index : Std.Usize

/-- [outside_tables::forms::Enrolled]
    Source: 'outside-tables/src/forms.rs' -/
structure forms.Enrolled where
  s1 : alloc.vec.Vec Std.U32
  wires : forms.Both
  products : forms.Both

/-- [outside_tables::coordinator::Pool]
    Source: 'outside-tables/src/coordinator.rs' -/
structure coordinator.Pool where
  signers : Std.U64
  key : forms.Enrolled
  free : Array (alloc.vec.Vec view.Name) 3#usize
  owed : alloc.vec.Vec Std.U8

/-- [outside_tables::coordinator::Run]
    Source: 'outside-tables/src/coordinator.rs' -/
structure coordinator.Run where
  pool : Std.Usize
  coin : view.Name
  positions : alloc.vec.Vec (Array view.Name 2#usize)
  first : Array Std.U8 64#usize
  seeds : alloc.vec.Vec Std.U8
  picks : alloc.vec.Vec frazil.view.Picked
  numbers : alloc.vec.Vec Std.U64
  checks : alloc.vec.Vec forms.Both
  asked : Array Std.Usize 2#usize
  pass : Option forms.Both
  response : alloc.vec.Vec Std.U32
  owed : alloc.vec.Vec Std.U8
  last : alloc.vec.Vec (Std.U8 × Std.Usize)

/-- [outside_tables::coordinator::Coordinator]
    Source: 'outside-tables/src/coordinator.rs' -/
structure coordinator.Coordinator where
  record : key.Record
  terms : seed_engine.keys.Terms
  table : moulin_core.pick.OffsetTable
  verifier : mldsa.verify.PublicKey
  schedule : coordinator.Schedule
  pools : alloc.vec.Vec coordinator.Pool
  batches : alloc.vec.Vec coordinator.Batch
  work : Option (order.Order × (Array Std.U8 64#usize) ×
    seed_engine.relay.Relay)
  turn : Std.Usize
  message : Option (Std.Usize × (Array Std.U8 64#usize))
  run : Option coordinator.Run
  counts : coordinator.Counts
  without : Std.U64

/-- [outside_tables::streams::Label]
    Source: 'outside-tables/src/streams.rs' -/
@[discriminant isize]
inductive streams.Label where
| Hand : view.Name → streams.Label
| Enrol : Array Std.U8 64#usize → Std.U64 → streams.Label

/-- [outside_tables::helper::Helper]
    Source: 'outside-tables/src/helper.rs' -/
structure helper.Helper where
  share : key.Share
  keys : seed_engine.keys.Keys
  layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  salt : Option seed_engine.name.Salt
  drawn : alloc.vec.Vec Std.U8
  work : Option batch.Batch
  used : Array Std.U64 2#usize
  without : Std.U64

/-- [outside_tables::pairs::Pairs]
    Source: 'outside-tables/src/pairs.rs' -/
structure pairs.Pairs where
  profile : outside_tables.profile.Profile
  me : Std.Usize
  helpers : Array Std.U8 64#usize
  lists : Array Std.U8 64#usize
  «name» : Array Std.U8 64#usize
  keys : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [outside_tables::key::Keygen]
    Source: 'outside-tables/src/key.rs' -/
structure key.Keygen where
  inner : frazil.keygen.Keygen
  stored : zeroize.Zeroizing (Array Std.U8 64#usize)

/-- [outside_tables::key::Host]
    Source: 'outside-tables/src/key.rs' -/
structure key.Host where
  inner : frazil.keygen.Host
  profile : outside_tables.profile.Profile
  tie : Array Std.U8 64#usize
  kid : Option (Array Std.U8 64#usize)

/-- [outside_tables::list::Lasting]
    Source: 'outside-tables/src/list.rs' -/
structure list.Lasting where
  record : key.Record
  table : moulin_core.pick.OffsetTable
  layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  me : Std.Usize
  without : Std.U64

/-- [outside_tables::list::Attempt]
    Source: 'outside-tables/src/list.rs' -/
structure list.Attempt where
  w : alloc.vec.Vec Std.U16
  d : Array Std.U8 64#usize
  shown : alloc.vec.Vec Std.U8

/-- [outside_tables::list::Step]
    Source: 'outside-tables/src/list.rs' -/
@[discriminant isize]
inductive list.Step where
| Listed : list.Step
| Masked : list.Step
| Opened : list.Step
| Answered : list.Step

/-- [outside_tables::list::Position]
    Source: 'outside-tables/src/list.rs' -/
structure list.Position where
  names : Array outside_tables.view.Name 2#usize
  turns : Array Std.Usize 2#usize
  attempt : list.Attempt
  step : list.Step
  shown : Option Std.U8
  pick : Option moulin_core.pick.Pick
  view : Array Std.U8 64#usize
  kit : Array forms.Both 2#usize

/-- [outside_tables::list::List]
    Source: 'outside-tables/src/list.rs' -/
structure list.List where
  coin : view.Name
  turn : Std.Usize
  commitments : alloc.vec.Vec Std.U8
  signers : alloc.vec.Vec Std.Usize
  mu : Array Std.U8 64#usize
  first : Array Std.U8 64#usize
  seeds : Option (alloc.vec.Vec Std.U8)
  key : forms.Enrolled
  positions : alloc.vec.Vec list.Position

/-- [outside_tables::pairs::Pairing]
    Source: 'outside-tables/src/pairs.rs' -/
structure pairs.Pairing where
  pairs : outside_tables.pairs.Pairs
  round : Std.Usize
  kems : alloc.vec.Vec Std.U8
  own : zeroize.Zeroizing (Array Std.U8 64#usize)
  fresh : zeroize.Zeroizing (Array Std.U8 64#usize)
  salt : Array Std.U8 64#usize

/-- [outside_tables::signer::Approval]
    Source: 'outside-tables/src/signer.rs' -/
structure signer.Approval where
  record : Array Std.U8 64#usize
  signers : Std.U64
  mu : Array Std.U8 64#usize

/-- [outside_tables::signer::Held]
    Source: 'outside-tables/src/signer.rs' -/
structure signer.Held where
  rid : Array Std.U8 64#usize
  order : outside_tables.order.Order
  attempts : alloc.vec.Vec (Option list.Attempt)
  kits : alloc.vec.Vec Bool
  coins : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))

/-- [outside_tables::signer::Signer]
    Source: 'outside-tables/src/signer.rs' -/
structure signer.Signer where
  s : list.Lasting
  salt : Option (Array Std.U8 64#usize)
  drawn : alloc.vec.Vec Std.U8
  live : Option ((Array Std.U8 64#usize) × order.Order)
  stock : alloc.vec.Vec signer.Held
  lists : alloc.vec.Vec list.List

end outside_tables
