-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.SeedEngine.Funs
import Rust.NunatakCores.Funs
import Rust.MoulinCore.Funs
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

namespace serac

/-- [serac::answer::Statistic]
    Source: 'serac/src/answer.rs' -/
structure answer.Statistic where
  c : alloc.vec.Vec Std.U64
  gamma : alloc.vec.Vec Std.U64

/-- [serac::profile::Kind]
    Source: 'serac/src/profile.rs' -/
@[discriminant isize]
inductive profile.Kind where
| First : profile.Kind
| Second : profile.Kind

/-- [serac::profile::Profile]
    Source: 'serac/src/profile.rs' -/
structure profile.Profile where
  kind : profile.Kind
  t : Std.Usize
  scale : Std.Usize
  cores : nunatak_cores.profile.Profile
  sealed : Bool

/-- [serac::view::Limits]
    Source: 'serac/src/view.rs' -/
structure view.Limits where
  profile : serac.profile.Profile
  window : alloc.vec.Vec (Std.I64 × Std.I64)
  slots : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) × (Array
    Std.U64 24#usize))
  without : Std.U64
  kid : Option (Array Std.U8 64#usize)

/-- [serac::deposits::Both]
    Source: 'serac/src/deposits.rs' -/
structure deposits.Both where
  p : alloc.vec.Vec seed_engine.prime.Six
  k : alloc.vec.Vec seed_engine.k.K

/-- [serac::answer::Names]
    Source: 'serac/src/answer.rs' -/
structure answer.Names where
  kit : ((Array Std.U8 64#usize) × Std.Usize)
  nonce : ((Array Std.U8 64#usize) × Std.Usize)

/-- [serac::key::Group]
    Source: 'serac/src/key.rs' -/
structure key.Group where
  profile : serac.profile.Profile
  holders : Array Std.U8 64#usize
  setup : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  t : Array (Array Std.U32 256#usize) 6#usize
  a : mldsa.ring.Matrix
  tr : Array Std.U8 64#usize

/-- [serac::key::Share]
    Source: 'serac/src/key.rs' -/
structure key.Share where
  group : key.Group
  me : Std.Usize
  own : Array Std.U8 32#usize
  s1 : alloc.vec.Vec (Array Std.U32 256#usize)
  s2 : alloc.vec.Vec (Array Std.U32 256#usize)
  ring : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  gamma : alloc.vec.Vec Std.U64
  tag : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K))
  tags : ((alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K))
  sigmas : alloc.vec.Vec seed_engine.fq.F
  origin : seed_engine.keys.Origin
  keys : Array Std.U8 64#usize

/-- [serac::items::Blinds]
    Source: 'serac/src/items.rs' -/
def _root_.serac.items.Blinds := seed_engine.prime.Six × seed_engine.k.K

/-- [serac::items::Kit]
    Source: 'serac/src/items.rs' -/
structure items.Kit where
  signers : Std.U32
  preparers : Std.U32
  slot : Std.Usize
  mask : Std.U64
  products : Array Std.U8 64#usize
  screens : (seed_engine.prime.Six × seed_engine.k.K)
  factors : alloc.vec.Vec (seed_engine.prime.Six × seed_engine.k.K)

/-- [serac::deposits::Places]
    Source: 'serac/src/deposits.rs' -/
@[discriminant isize]
inductive deposits.Places where
| Pool : deposits.Places
| Kit : Std.Usize → deposits.Places
| Nonce : Array Std.U8 64#usize → Std.Usize → deposits.Places

/-- [serac::attempts::Block]
    Source: 'serac/src/attempts.rs' -/
structure attempts.Block where
  signers : Std.U32
  stage : Std.Usize
  points : alloc.vec.Vec Std.U32
  bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [serac::attempts::Attempt]
    Source: 'serac/src/attempts.rs' -/
structure attempts.Attempt where
  void : Bool
  difference : alloc.vec.Vec Std.U32
  w : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  y : alloc.vec.Vec Std.U32
  zeta : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)
  shown : (seed_engine.fq.F × seed_engine.k.K)

/-- [serac::attempts::Made]
    Source: 'serac/src/attempts.rs' -/
structure attempts.Made where
  digest : Array Std.U8 64#usize
  blocks : alloc.vec.Vec (Std.Usize × serac.attempts.Block)
  attempts : alloc.vec.Vec serac.attempts.Attempt

/-- [serac::attempts::Layout]
    Source: 'serac/src/attempts.rs' -/
structure attempts.Layout where
  signers : Std.U32
  «from» : alloc.vec.Vec (alloc.vec.Vec nunatak_cores.layout.Origin)
  new : Std.Usize
  slots : alloc.vec.Vec nunatak_cores.layout.Slot
  difference : (seed_engine.program.Place × seed_engine.program.Public ×
    seed_engine.program.Public)
  tags : alloc.vec.Vec nunatak_cores.layout.Tags

/-- [serac::order::Name]
    Source: 'serac/src/order.rs' -/
structure order.Name where
  batch : Array Std.U8 64#usize
  index : Std.Usize

/-- [serac::attempts::Batch]
    Source: 'serac/src/attempts.rs' -/
structure attempts.Batch where
  run : seed_engine.run.Run
  layout : attempts.Layout
  rank : Option Std.Usize
  core : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  carried : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)))
  y : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  low : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [serac::items::Nonce]
    Source: 'serac/src/items.rs' -/
structure items.Nonce where
  signers : Std.U32
  preparers : Std.U32
  share : alloc.vec.Vec Std.U32
  u : alloc.vec.Vec Std.U64

/-- [serac::pool::Item]
    Source: 'serac/src/pool.rs' -/
@[discriminant isize]
inductive pool.Item where
| Block : attempts.Block → pool.Item
| Nonce : items.Nonce → Option (Array Std.U8 64#usize) → pool.Item

/-- [serac::pool::State]
    Source: 'serac/src/pool.rs' -/
@[discriminant isize]
inductive pool.State where
| Free : pool.State
| Locked : pool.State
| Bound : Array Std.U8 64#usize → Std.Usize → pool.State

/-- [serac::pool::Held]
    Source: 'serac/src/pool.rs' -/
structure pool.Held where
  «name» : order.Name
  item : pool.Item
  state : pool.State

/-- [serac::noise::Noise]
    Source: 'serac/src/noise.rs' -/
structure noise.Noise where
  chains : Array moulin_core.gauss.widths.Gaussian 2#usize

/-- [serac::coordinator::Known]
    Source: 'serac/src/coordinator.rs' -/
structure coordinator.Known where
  «name» : order.Name
  part : Std.Usize
  state : serac.pool.State
  pool : Option (Array Std.U8 64#usize)
  sums : deposits.Both

/-- [serac::coordinator::Kits]
    Source: 'serac/src/coordinator.rs' -/
structure coordinator.Kits where
  «name» : Array Std.U8 64#usize
  sums : deposits.Both
  free : alloc.vec.Vec (Std.Usize × deposits.Both)

/-- [serac::coordinator::Ready]
    Source: 'serac/src/coordinator.rs' -/
structure coordinator.Ready where
  batch : Array Std.U8 64#usize
  k : Std.Usize
  names : alloc.vec.Vec order.Name
  difference : alloc.vec.Vec Std.U32

/-- [serac::view::View]
    Source: 'serac/src/view.rs' -/
structure view.View where
  mu : Array Std.U8 64#usize
  difference : alloc.vec.Vec Std.U32
  parts : alloc.vec.Vec (Std.Usize × Std.Usize × Std.U32)
  top : alloc.vec.Vec Std.U64
  w1 : Array (Array Std.U32 256#usize) 6#usize
  c_tilde : Array Std.U8 64#usize
  c : Array Std.U32 256#usize
  square : Array Std.I64 128#usize
  low : alloc.vec.Vec Std.U32
  d : Std.U64

/-- [serac::coordinator::Live]
    Source: 'serac/src/coordinator.rs' -/
structure coordinator.Live where
  of : coordinator.Ready
  view : serac.view.View
  d : Array Std.U8 64#usize
  sent : Std.Usize
  common : alloc.vec.Vec Std.U8
  «private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  pool : Array Std.U8 64#usize
  kit : deposits.Both
  nonce : deposits.Both

/-- [serac::order::Task]
    Source: 'serac/src/order.rs' -/
@[discriminant isize]
inductive order.Task where
| Attempts :
  Std.Usize →
  alloc.vec.Vec (alloc.vec.Vec (Option order.Name)) →
  order.Task
| Nonces : Std.Usize → Option (Array Std.U8 64#usize) → order.Task
| Kits : Std.Usize → order.Task

/-- [serac::order::Order]
    Source: 'serac/src/order.rs' -/
structure order.Order where
  signers : Std.U32
  task : order.Task

/-- [serac::coordinator::Work]
    Source: 'serac/src/coordinator.rs' -/
structure coordinator.Work where
  relay : seed_engine.relay.Relay
  layout : Option attempts.Layout
  order : serac.order.Order

/-- [serac::coordinator::Counts]
    Source: 'serac/src/coordinator.rs' -/
structure coordinator.Counts where
  started : Std.U64
  tried : Std.U64
  stages : Std.U64
  kits : Std.U64
  nonces : Std.U64
  passed : Std.U64
  void : Std.U64
  lost : (Std.U64 × Std.U64)

/-- [serac::coordinator::Want]
    Source: 'serac/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Want where
| Attempts : coordinator.Want
| Nonces : coordinator.Want
| Kits : coordinator.Want

/-- [serac::coordinator::Turn]
    Source: 'serac/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn where
| Send : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn
| Signed : alloc.vec.Vec Std.U8 → coordinator.Turn
| Empty : coordinator.Want → coordinator.Turn

/-- [serac::coordinator::Coordinator]
    Source: 'serac/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : serac.key.Group
  key : mldsa.verify.PublicKey
  terms : seed_engine.keys.Terms
  limits : view.Limits
  signers : Std.U32
  turn : Std.Usize
  items : alloc.vec.Vec coordinator.Known
  pools : alloc.vec.Vec coordinator.Kits
  spent : alloc.vec.Vec order.Name
  dropped : alloc.vec.Vec order.Name
  asked : (Std.Usize × Std.Usize)
  ready : alloc.vec.Vec coordinator.Ready
  work : Option coordinator.Work
  message : Option ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))
  current : Option coordinator.Live
  ahead : Option coordinator.Live
  ahead_due : Bool
  waits : Bool
  closing : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)
  told : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)
  named : Option order.Name
  look_ahead : Bool
  counts : coordinator.Counts

/-- Trait declaration: [serac::tables::Sums]
    Source: 'serac/src/tables.rs' -/
structure tables.Sums (Self : Type) (Self_Clause0_Bits : Type)
  (Self_Clause0_Shown : Type) where
  nunatak_corescircuitGatesInst : nunatak_cores.circuit.Gates Self
    Self_Clause0_Bits Self_Clause0_Shown
  sum : Self → Slice Self_Clause0_Bits → Bool → Result (Self_Clause0_Bits ×
    Self)

/-- [serac::nonces::Slot]
    Source: 'serac/src/nonces.rs' -/
structure nonces.Slot where
  lifted : alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)
  kept : alloc.vec.Vec seed_engine.program.Public
  x : seed_engine.program.Wire
  key : seed_engine.program.Wire
  mask : Array seed_engine.program.Wire 3#usize
  shown : seed_engine.program.Public

/-- [serac::nonces::Layout]
    Source: 'serac/src/nonces.rs' -/
structure nonces.Layout where
  sets : (Std.U32 × Std.U32)
  count : Std.Usize
  slots : alloc.vec.Vec nonces.Slot

/-- [serac::kits::Slot]
    Source: 'serac/src/kits.rs' -/
structure kits.Slot where
  mask : (seed_engine.program.Wire × seed_engine.program.Wire)
  lifted : alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)
  covered : (seed_engine.program.Wire × seed_engine.program.Public ×
    (alloc.vec.Vec seed_engine.program.Public))
  products : alloc.vec.Vec seed_engine.program.Wire

/-- [serac::kits::Layout]
    Source: 'serac/src/kits.rs' -/
structure kits.Layout where
  sets : (Std.U32 × Std.U32)
  count : Std.Usize
  slots : alloc.vec.Vec kits.Slot
  first : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)

/-- [serac::dealer::Known]
    Source: 'serac/src/dealer.rs' -/
structure dealer.Known where
  profile : serac.profile.Profile
  kems : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  setup : Option (alloc.vec.Vec Std.U8)
  dealer : Array Std.U8 64#usize

/-- [serac::key::Place]
    Source: 'serac/src/key.rs' -/
structure key.Place where
  «at» : Std.Usize
  «over» : Std.U64

/-- [serac::keygen::compare::Tree]
    Source: 'serac/src/keygen/compare.rs' -/
structure keygen.compare.Tree where
  «from» : Std.Usize
  levels : alloc.vec.Vec ((Array seed_engine.program.Wire 3#usize) ×
    seed_engine.program.Wire)

/-- [serac::keygen::program::Turns]
    Source: 'serac/src/keygen/program.rs' -/
structure keygen.program.Turns where
  program : seed_engine.program.Program
  n : Std.Usize
  f : Std.Usize
  places : Std.Usize

/-- [serac::keygen::compare::Nodes]
    Source: 'serac/src/keygen/compare.rs' -/
structure keygen.compare.Nodes where
  count : Std.Usize
  below : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  equal : zeroize.Zeroizing (alloc.vec.Vec Std.U64)

/-- [serac::keygen::program::Layout]
    Source: 'serac/src/keygen/program.rs' -/
structure keygen.program.Layout where
  trits_p : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire
    × seed_engine.program.Public)
  trits_q : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire
    × seed_engine.program.Public)
  bits : (seed_engine.program.Wire × seed_engine.program.Public)
  tags : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)
  mask : (seed_engine.program.Wire × seed_engine.program.Wire × (alloc.vec.Vec
    seed_engine.program.Wire))
  moves : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)
  s1 : seed_engine.program.Wire
  zeros : Array seed_engine.program.Wire 2#usize
  gamma : seed_engine.program.Wire
  squares : (seed_engine.program.Wire × seed_engine.program.Wire)
  trees : Array keygen.compare.Tree 2#usize
  under : (seed_engine.program.Wire × seed_engine.program.Public)
  sums : (seed_engine.program.Wire × seed_engine.program.Public)
  inside : Array seed_engine.program.Wire 2#usize
  passes : seed_engine.program.Public
  rho : seed_engine.program.Public
  factor : Option seed_engine.program.Wire
  sigmas : alloc.vec.Vec seed_engine.program.Wire
  t : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public)

/-- [serac::keygen::Keygen]
    Source: 'serac/src/keygen.rs' -/
structure keygen.Keygen where
  profile : serac.profile.Profile
  me : Std.Usize
  setup : Array Std.U8 64#usize
  keys : Array Std.U8 64#usize
  layout : keygen.program.Layout
  waiting : Option (seed_engine.name.Salt × seed_engine.program.Plan)
  run : Option seed_engine.run.Run
  fresh : Array Std.U8 32#usize
  bits : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  nodes : keygen.compare.Nodes
  s1 : alloc.vec.Vec (Array Std.U32 256#usize)
  s2 : alloc.vec.Vec (Array Std.U32 256#usize)
  without : Std.U64
  shut : Bool

/-- [serac::keygen::Host]
    Source: 'serac/src/keygen.rs' -/
structure keygen.Host where
  profile : serac.profile.Profile
  terms : seed_engine.keys.Terms
  setup : Array Std.U8 64#usize
  plan : Option seed_engine.program.Plan
  relay : Option seed_engine.relay.Relay

/-- [serac::kits::Batch]
    Source: 'serac/src/kits.rs' -/
structure kits.Batch where
  run : seed_engine.run.Run
  layout : kits.Layout

/-- [serac::nonces::Batch]
    Source: 'serac/src/nonces.rs' -/
structure nonces.Batch where
  run : seed_engine.run.Run
  layout : nonces.Layout

/-- [serac::party::Approval]
    Source: 'serac/src/party.rs' -/
structure party.Approval where
  key : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))
  signers : Std.U32
  message : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize

/-- [serac::party::Running]
    Source: 'serac/src/party.rs' -/
@[discriminant isize]
inductive party.Running where
| Attempts : attempts.Batch → party.Running
| Nonces : nonces.Batch → party.Running
| Kits : kits.Batch → party.Running

/-- [serac::pool::Flight]
    Source: 'serac/src/pool.rs' -/
structure pool.Flight where
  message : Array Std.U8 64#usize
  view : serac.view.View
  d : Array Std.U8 64#usize
  sent : Std.Usize
  waits : Bool
  rest : alloc.vec.Vec Std.U32
  kit : Option (order.Name × items.Kit × answer.Statistic)
  point : Std.U64
  own : (seed_engine.fq.F × seed_engine.k.K)
  opened : alloc.vec.Vec Std.U8

/-- [serac::pool::Open]
    Source: 'serac/src/pool.rs' -/
structure pool.Open where
  batch : Array Std.U8 64#usize
  k : Std.Usize
  signers : Std.U32
  names : alloc.vec.Vec order.Name
  data : attempts.Attempt
  flight : Option pool.Flight

/-- [serac::pool::Pool]
    Source: 'serac/src/pool.rs' -/
structure pool.Pool where
  items : alloc.vec.Vec pool.Held
  kits : alloc.vec.Vec (order.Name × serac.items.Kit)
  pools : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U32 × serac.items.Blinds)
  attempts : alloc.vec.Vec pool.Open

/-- [serac::party::Party]
    Source: 'serac/src/party.rs' -/
structure party.Party where
  share : key.Share
  keys : seed_engine.keys.Keys
  layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  limits : view.Limits
  noise : serac.noise.Noise
  salt : Option seed_engine.name.Salt
  last : Option (Array Std.U8 64#usize)
  work : Option (party.Running × order.Order)
  pool : serac.pool.Pool
  used : (Std.U64 × Std.U64)
  batches : Std.U64
  admitted : alloc.vec.Vec Std.U32

/-- [serac::sign::Step]
    Source: 'serac/src/sign.rs' -/
structure sign.Step where
  signers : Std.U32
  d : Array Std.U8 64#usize

/-- [serac::release::Wires]
    Source: 'serac/src/release.rs' -/
structure release.Wires where
  top : alloc.vec.Vec seed_engine.k.K
  low : seed_engine.fq.F
  gap : Std.U64
  test : seed_engine.k.K

/-- [serac::release::Sources]
    Source: 'serac/src/release.rs' -/
structure release.Sources where
  plan : seed_engine.program.Plan
  keys : alloc.vec.Vec (Array seed_engine.program.Wire 3#usize)
  top : alloc.vec.Vec seed_engine.program.Wire
  blinds : Array seed_engine.program.Wire 3#usize

end serac
