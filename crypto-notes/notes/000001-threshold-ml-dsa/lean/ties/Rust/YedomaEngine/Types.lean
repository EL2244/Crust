-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Yedoma.Funs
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
import Rust.YedomaEngine.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::batch::Held]
    Source: 'yedoma/src/batch.rs' -/
structure batch.Held where
  y : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  summands : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  own : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [yedoma::layout::GateRun]
    Source: 'yedoma/src/layout.rs' -/
structure layout.GateRun where
  senders : alloc.vec.Vec Std.Usize
  set : Std.U32
  bits : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)
  mu : seed_engine.program.Wire
  sum : (seed_engine.program.Place × seed_engine.program.Public)
  side : seed_engine.program.Wire

/-- [yedoma::deal::Lines]
    Source: 'yedoma/src/deal.rs' -/
structure deal.Lines where
  long : Bool
  groups : Std.Usize
  each : Std.Usize
  pools : alloc.vec.Vec (Std.Usize × Std.Usize)
  words : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize))

/-- [yedoma::layout::Rounding]
    Source: 'yedoma/src/layout.rs' -/
structure layout.Rounding where
  lines : deal.Lines
  runs : alloc.vec.Vec (Std.Usize × Std.Usize × (alloc.vec.Vec Std.Usize))
  opened : alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)
  tops : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)

/-- [yedoma::layout::Digits]
    Source: 'yedoma/src/layout.rs' -/
structure layout.Digits where
  bits : Std.Usize
  picks : seed_engine.program.Picks
  «have» : seed_engine.program.Public
  rest : alloc.vec.Vec seed_engine.program.Public
  theta : alloc.vec.Vec seed_engine.program.Public
  «at» : alloc.vec.Vec Std.Usize

/-- [yedoma::layout::Sort]
    Source: 'yedoma/src/layout.rs' -/
structure layout.Sort where
  kind : profile.Kind
  first : Std.Usize
  count : Std.Usize
  places : Option seed_engine.program.Picks
  digits : alloc.vec.Vec layout.Digits
  «from» : Std.Usize
  lambda : Option seed_engine.program.Wire

/-- [yedoma::layout::Slot]
    Source: 'yedoma/src/layout.rs' -/
structure layout.Slot where
  sorts : alloc.vec.Vec layout.Sort
  nonces : deal.Lines
  pools : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.Usize))
  top : alloc.vec.Vec seed_engine.program.Public
  rounding : Option layout.Rounding
  digits : deal.Lines
  digit_top : alloc.vec.Vec seed_engine.program.Public
  masks : deal.Lines
  mask_of : alloc.vec.Vec Std.U32
  high : alloc.vec.Vec seed_engine.program.Wire
  low : alloc.vec.Vec seed_engine.program.Wire

/-- [yedoma::deal::Bin]
    Source: 'yedoma/src/deal.rs' -/
structure deal.Bin where
  owner : Std.Usize
  slot : Std.Usize
  long : Bool
  late : Bool
  count : Std.Usize
  entries : alloc.vec.Vec Std.Usize
  inputs : alloc.vec.Vec seed_engine.program.Wire

/-- [yedoma::deal::Owner]
    Source: 'yedoma/src/deal.rs' -/
@[discriminant isize]
inductive deal.Owner where
| Dealer : Std.Usize → Std.Usize → Std.Usize → deal.Owner
| Outside : Std.U32 → deal.Owner

/-- [yedoma::deal::Entry]
    Source: 'yedoma/src/deal.rs' -/
structure deal.Entry where
  owner : deal.Owner
  count : Std.Usize
  slots : (Std.Usize × Std.Usize)
  long : Bool
  late : Bool
  source : Option seed_engine.program.Wire
  side : Option seed_engine.program.Wire
  bits : alloc.vec.Vec seed_engine.program.Wire

/-- [yedoma::deal::Dealing]
    Source: 'yedoma/src/deal.rs' -/
structure deal.Dealing where
  code : profile.Code
  preparers : Std.U32
  turn : Std.Usize
  entries : alloc.vec.Vec deal.Entry
  bins : alloc.vec.Vec deal.Bin

/-- [yedoma::layout::Layout]
    Source: 'yedoma/src/layout.rs' -/
structure layout.Layout where
  profile : yedoma.profile.Profile
  order : items.Order
  dealing : deal.Dealing
  slots : alloc.vec.Vec (Std.Usize × layout.Slot)
  powers : alloc.vec.Vec (Array (alloc.vec.Vec seed_engine.program.Wire)
    3#usize)
  gates : alloc.vec.Vec layout.GateRun
  lists : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32))
  rounds : Array Std.Usize 4#usize

/-- [yedoma::batch::Batch]
    Source: 'yedoma/src/batch.rs' -/
structure batch.Batch where
  run : seed_engine.run.Run
  layout : yedoma.layout.Layout
  me : Std.Usize
  held : Array (alloc.vec.Vec batch.Held) 3#usize
  named : alloc.vec.Vec (Array (Std.Usize × Std.Usize) 2#usize)
  gates : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [yedoma::batch::Lined]
    Source: 'yedoma/src/batch.rs' -/
structure batch.Lined where
  mixed : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  words : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  own : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- Trait declaration: [yedoma::sign::Shown]
    Source: 'yedoma/src/sign.rs' -/
structure sign.Shown (Self : Type) where
  bits : Self → seed_engine.program.Public → Result (Slice Std.U64)
  residues : Self → seed_engine.program.Public → Result (Slice Std.U32)

/-- [yedoma::batch::Carried]
    Source: 'yedoma/src/batch.rs' -/
structure batch.Carried where
  known : alloc.vec.Vec (items.Origin × items.New)
  kinds : alloc.vec.Vec profile.Kind
  held : alloc.vec.Vec batch.Held

/-- [yedoma::gates::Builder]
    Source: 'yedoma/src/gates.rs' -/
structure gates.Builder where
  program : seed_engine.program.Program
  preparers : Std.U32
  narrow : Std.Usize
  turn : Std.Usize
  lists : alloc.vec.Vec (seed_engine.program.Picks × (alloc.vec.Vec Std.U32))
  slot : Std.Usize
  slots : Std.Usize
  runs : alloc.vec.Vec (Std.Usize × Std.Usize)
  tops : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)
  guards : Std.U32

/-- [yedoma::layout::Drawn]
    Source: 'yedoma/src/layout.rs' -/
structure layout.Drawn where
  near : alloc.vec.Vec (alloc.vec.Vec (seed_engine.program.Wire ×
    (alloc.vec.Vec seed_engine.program.Wire)))
  bits : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  nonces : Std.Usize
  digits : Std.Usize
  steady : Bool

/-- [yedoma::deal::Pool]
    Source: 'yedoma/src/deal.rs' -/
structure deal.Pool where
  lines : Std.Usize
  slot : Std.Usize
  turn : Option Std.Usize

/-- [yedoma::deal::Late]
    Source: 'yedoma/src/deal.rs' -/
@[discriminant isize]
inductive deal.Late where
| No : deal.Late
| First : deal.Late
| All : deal.Late

/-- [yedoma::batch::Read]
    Source: 'yedoma/src/batch.rs' -/
structure batch.Read where
  hot : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  zeta : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [yedoma::batch::Watch]
    Source: 'yedoma/src/batch.rs' -/
structure batch.Watch where
  relay : seed_engine.relay.Relay
  layout : yedoma.layout.Layout
  rid : Array Std.U8 64#usize

/-- [yedoma::coordinator::Known]
    Source: 'yedoma/src/coordinator.rs' -/
structure coordinator.Known where
  «name» : items.Name
  origin : items.Origin
  kind : profile.Kind
  new : items.New
  bits : Std.Usize
  state : pool.State

/-- [yedoma::sign::Facts]
    Source: 'yedoma/src/sign.rs' -/
structure sign.Facts where
  rid : Array Std.U8 64#usize
  index : Array Std.Usize 3#usize
  bits : Array Std.Usize 3#usize
  long : Array Std.Usize 2#usize

/-- [yedoma::coordinator::Ready]
    Source: 'yedoma/src/coordinator.rs' -/
structure coordinator.Ready where
  «name» : items.Name
  kept : items.Name
  facts : sign.Facts

/-- [yedoma::coordinator::Work]
    Source: 'yedoma/src/coordinator.rs' -/
structure coordinator.Work where
  watch : Option batch.Watch
  order : items.Order

/-- [yedoma::sign::Stage]
    Source: 'yedoma/src/sign.rs' -/
@[discriminant isize]
inductive sign.Stage where
| Top : sign.Stage
| Fetch : Std.Usize → sign.Stage
| Shift : Std.Usize → sign.Stage
| Mark : Std.Usize → sign.Stage
| Check : Std.Usize → sign.Stage
| Low : sign.Stage
| Band : sign.Stage
| Release : sign.Stage

/-- [yedoma::sign::Places]
    Source: 'yedoma/src/sign.rs' -/
structure sign.Places where
  fetch : alloc.vec.Vec seed_engine.program.Dot
  fetched : alloc.vec.Vec seed_engine.program.Wire
  early : alloc.vec.Vec seed_engine.program.Early
  shift : alloc.vec.Vec seed_engine.program.Public
  v : alloc.vec.Vec Std.U32
  mark : Option seed_engine.program.Public

/-- [yedoma::sign::Try]
    Source: 'yedoma/src/sign.rs' -/
structure sign.Try where
  facts : sign.Facts
  top : alloc.vec.Vec seed_engine.program.Public
  w1 : Array (Array Std.U32 256#usize) 6#usize
  c_tilde : Array Std.U8 64#usize
  c : Array Std.U32 256#usize
  parts : Array sign.Places 3#usize
  alive : Bool

/-- [yedoma::sign::Want]
    Source: 'yedoma/src/sign.rs' -/
@[discriminant isize]
inductive sign.Want where
| Top : Std.Usize → Std.Usize → Std.Usize → Std.Usize → sign.Want
| Shifts : Std.Usize → Std.Usize → Std.Usize → sign.Want
| Inner : Std.Usize → Std.Usize → Std.Usize → sign.Want
| Outer : Std.Usize → Std.Usize → Std.Usize → sign.Want
| Masks : Std.Usize → Std.Usize → Std.Usize → sign.Want
| Mark : Std.Usize → Std.Usize → Std.Usize → sign.Want
| Low : Std.Usize → Std.Usize → Std.Usize → Std.Usize → sign.Want
| Band : Std.Usize → Std.Usize → sign.Want
| Release : Std.Usize → Std.Usize → Std.Usize → Std.Usize → sign.Want

/-- [yedoma::sign::Script]
    Source: 'yedoma/src/sign.rs' -/
structure sign.Script where
  program : seed_engine.program.Program
  p : profile.Profile
  limits : rule.Limits
  online : Std.U32
  mu : Array Std.U8 64#usize
  gates : Std.Usize
  done : Std.Usize
  check : Option seed_engine.program.Check
  stage : sign.Stage
  tries : alloc.vec.Vec sign.Try
  current : Std.Usize
  begun : Std.Usize
  pieces : alloc.vec.Vec seed_engine.program.Public
  v : alloc.vec.Vec Std.U32
  shifts : alloc.vec.Vec Std.I32
  count : yedoma.count.Count
  wants : alloc.vec.Vec (seed_engine.program.Wire × sign.Want)
  spend : alloc.vec.Vec Std.Usize
  spend_gate : Bool

/-- [yedoma::sign::Request]
    Source: 'yedoma/src/sign.rs' -/
structure sign.Request where
  online : Std.U32
  approvers : Std.U32
  mu : Array Std.U8 64#usize
  message : Array Std.U8 64#usize
  approved : Option (Array Std.U8 64#usize)
  attempts : alloc.vec.Vec items.Name
  gates : alloc.vec.Vec items.Name

/-- [yedoma::coordinator::Live]
    Source: 'yedoma/src/coordinator.rs' -/
structure coordinator.Live where
  request : sign.Request
  «name» : Array Std.U8 64#usize
  kept : alloc.vec.Vec items.Name
  script : sign.Script
  relay : seed_engine.relay.Relay
  asks : Bool
  spent : Std.U32

/-- [yedoma::coordinator::Counts]
    Source: 'yedoma/src/coordinator.rs' -/
structure coordinator.Counts where
  runs : Std.U64
  started : Std.U64
  kept : Std.U64
  gates : Std.U64
  bands : Std.U64
  released : Std.U64
  void : Std.U64

/-- [yedoma::coordinator::Turn]
    Source: 'yedoma/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn where
| Send : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn
| Signed : alloc.vec.Vec Std.U8 → coordinator.Turn
| Empty : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn

/-- [yedoma::coordinator::Coordinator]
    Source: 'yedoma/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : yedoma.key.Group
  key : mldsa.verify.PublicKey
  terms : seed_engine.keys.Terms
  setup : Array Std.U8 64#usize
  limits : rule.Limits
  preparers : Std.U32
  parts : alloc.vec.Vec coordinator.Known
  gates : alloc.vec.Vec items.Name
  ready : alloc.vec.Vec coordinator.Ready
  stale : alloc.vec.Vec (items.Name × Std.U32)
  asked : Std.Usize
  ended : Option ((Array Std.U8 64#usize) × items.Order)
  work : Option coordinator.Work
  message : Option ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))
  live : Option coordinator.Live
  approved : Option (Array Std.U8 64#usize)
  turn : Std.Usize
  online : Std.U32
  approvers : Std.U32
  at_once : Std.Usize
  ahead : Bool
  counts : coordinator.Counts

/-- [yedoma::sign::Flow]
    Source: 'yedoma/src/sign.rs' -/
@[discriminant isize]
inductive sign.Flow where
| Send : Option seed_engine.program.Plan → sign.Flow
| Close : sign.Flow
| Released : sign.Flow

/-- [yedoma::keygen::Slot]
    Source: 'yedoma/src/keygen.rs' -/
structure keygen.Slot where
  count : Std.Usize
  lines : Array deal.Lines 2#usize
  trits : (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)
  opened : alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)
  picks : seed_engine.program.Picks
  digits : alloc.vec.Vec seed_engine.program.Public
  long : Option (seed_engine.program.Wire × seed_engine.program.Wire)
  short : Option (seed_engine.program.Wire × (alloc.vec.Vec
    seed_engine.program.Wire))

/-- [yedoma::keygen::Layout]
    Source: 'yedoma/src/keygen.rs' -/
structure keygen.Layout where
  code : profile.Code
  dealing : deal.Dealing
  slots : alloc.vec.Vec keygen.Slot
  tops : Std.Usize
  rho : seed_engine.program.Public
  t : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)

/-- [yedoma::keygen::First]
    Source: 'yedoma/src/keygen.rs' -/
structure keygen.First where
  count : Std.Usize
  lines : Array deal.Lines 2#usize
  trits : (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)
  opened : alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)

/-- [yedoma::keygen::Keygen]
    Source: 'yedoma/src/keygen.rs' -/
structure keygen.Keygen where
  profile : yedoma.profile.Profile
  terms : seed_engine.keys.Terms
  setup : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  me : Std.Usize
  layout : keygen.Layout
  waiting : Option (seed_engine.name.Salt × seed_engine.program.Plan)
  run : Option seed_engine.run.Run
  drawn : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  kept : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  long : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  short : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [yedoma::keygen::Host]
    Source: 'yedoma/src/keygen.rs' -/
structure keygen.Host where
  profile : yedoma.profile.Profile
  terms : seed_engine.keys.Terms
  setup : Array Std.U8 64#usize
  plan : Option seed_engine.program.Plan
  relay : Option seed_engine.relay.Relay

/-- [yedoma::party::Approval]
    Source: 'yedoma/src/party.rs' -/
structure party.Approval where
  kid : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  message : Array Std.U8 64#usize

/-- [yedoma::party::Work]
    Source: 'yedoma/src/party.rs' -/
structure party.Work where
  batch : Option yedoma.batch.Batch
  order : items.Order

/-- [yedoma::party::Flight]
    Source: 'yedoma/src/party.rs' -/
structure party.Flight where
  request : sign.Request
  «name» : Array Std.U8 64#usize
  script : sign.Script
  run : seed_engine.run.Run
  asks : Bool

/-- [yedoma::party::Party]
    Source: 'yedoma/src/party.rs' -/
structure party.Party where
  share : key.Share
  keys : seed_engine.keys.Keys
  limits : rule.Limits
  salt : Option seed_engine.name.Salt
  last : Option (Array Std.U8 64#usize)
  work : Option party.Work
  pool : yedoma.pool.Pool
  flight : Option party.Flight
  approved : Option ((Array Std.U8 64#usize) × sign.Request)
  joined : Array Std.U64 2#usize
  guards : alloc.vec.Vec Std.U32

/-- [yedoma::sign::Head]
    Source: 'yedoma/src/sign.rs' -/
structure sign.Head where
  request : sign.Request
  kept : Bool
  counts : (Std.Usize × Std.Usize)

end yedoma
