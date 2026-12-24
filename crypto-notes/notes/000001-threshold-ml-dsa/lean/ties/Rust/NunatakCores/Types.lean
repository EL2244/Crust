-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.SeedEngine.Funs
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

namespace nunatak_cores

/-- [nunatak_cores::profile::Roles]
    Source: 'nunatak-cores/src/profile.rs' -/
structure profile.Roles where
  signers : Std.U32
  preparers : Std.U32
  order : alloc.vec.Vec Std.Usize

/-- [nunatak_cores::layout::Ties]
    Source: 'nunatak-cores/src/layout.rs' -/
structure layout.Ties where
  side : seed_engine.program.Wire
  tie : seed_engine.program.Tie
  factors : seed_engine.program.Factors

/-- [nunatak_cores::layout::Piece]
    Source: 'nunatak-cores/src/layout.rs' -/
structure layout.Piece where
  random : alloc.vec.Vec seed_engine.program.Wire
  inputs : alloc.vec.Vec seed_engine.program.Wire
  odd : Std.U32

/-- [nunatak_cores::layout::Masks]
    Source: 'nunatak-cores/src/layout.rs' -/
structure layout.Masks where
  pieces : alloc.vec.Vec (layout.Piece × layout.Piece)
  joint : Option (seed_engine.program.Wire × seed_engine.program.Public)

/-- [nunatak_cores::layout::Fresh]
    Source: 'nunatak-cores/src/layout.rs' -/
structure layout.Fresh where
  places : Std.Usize
  groups : Std.Usize
  digits : Std.Usize
  top : Std.Usize
  xi : alloc.vec.Vec seed_engine.program.Wire
  inputs : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)
  set : alloc.vec.Vec seed_engine.program.Wire
  kept : alloc.vec.Vec seed_engine.program.Wire
  g : alloc.vec.Vec seed_engine.program.Public

/-- [nunatak_cores::layout::Slot]
    Source: 'nunatak-cores/src/layout.rs' -/
structure layout.Slot where
  runs : Array (alloc.vec.Vec (Std.Usize × Std.Usize)) 2#usize
  counts : Array Std.Usize 2#usize
  nonces : Option layout.Fresh
  blocks : Option layout.Fresh
  carried : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize
  dithers : alloc.vec.Vec seed_engine.program.Wire
  masks : Option layout.Masks
  ties : Option layout.Ties
  j : alloc.vec.Vec seed_engine.program.Public
  w : alloc.vec.Vec seed_engine.program.Wire

/-- [nunatak_cores::layout::Origin]
    Source: 'nunatak-cores/src/layout.rs' -/
@[discriminant isize]
inductive layout.Origin where
| New : Std.Usize → layout.Origin
| Carried : Std.Usize → Std.Usize → layout.Origin

/-- [nunatak_cores::layout::Tags]
    Source: 'nunatak-cores/src/layout.rs' -/
structure layout.Tags where
  residues : (seed_engine.program.Place × seed_engine.program.Wire)
  bits : (seed_engine.program.Place × seed_engine.program.Wire)

/-- [nunatak_cores::layout::Layout]
    Source: 'nunatak-cores/src/layout.rs' -/
structure layout.Layout where
  roles : profile.Roles
  «from» : alloc.vec.Vec (alloc.vec.Vec layout.Origin)
  slots : alloc.vec.Vec layout.Slot
  difference : (seed_engine.program.Place × seed_engine.program.Public)
  voids : Option seed_engine.program.Public
  tags : alloc.vec.Vec layout.Tags

/-- [nunatak_cores::batch::Batch]
    Source: 'nunatak-cores/src/batch.rs' -/
structure batch.Batch where
  run : seed_engine.run.Run
  layout : nunatak_cores.layout.Layout
  rank : Option Std.Usize
  nonce : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  core : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  carried : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) 2#usize)
  g : alloc.vec.Vec Std.U8
  own : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  mask : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  low : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  joint : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  shared : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  difference : alloc.vec.Vec Std.U32

/-- [nunatak_cores::profile::Form]
    Source: 'nunatak-cores/src/profile.rs' -/
@[discriminant isize]
inductive profile.Form where
| Exact : profile.Form
| Coarse : profile.Form

/-- [nunatak_cores::profile::Profile]
    Source: 'nunatak-cores/src/profile.rs' -/
structure profile.Profile where
  form : profile.Form
  n : Std.Usize
  f : Std.Usize
  stages : Std.Usize
  nonce_digits : Std.Usize
  block_digits : Std.Usize
  middle : Std.Usize
  cell_bits : Std.Usize
  masks : Array Std.Usize 4#usize
  slots : Std.Usize
  approvers : Std.Usize
  sealed : Bool

/-- [nunatak_cores::profile::Chain]
    Source: 'nunatak-cores/src/profile.rs' -/
structure profile.Chain where
  summands : Std.Usize
  inner : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32))
  lines : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × Std.I32))

/-- [nunatak_cores::profile::Range]
    Source: 'nunatak-cores/src/profile.rs' -/
structure profile.Range where
  nonce : (Std.I64 × Std.I64)
  block : (Std.I64 × Std.I64)
  centres : (Std.I64 × Std.I64)

/-- [nunatak_cores::key::Group]
    Source: 'nunatak-cores/src/key.rs' -/
structure key.Group where
  profile : nunatak_cores.profile.Profile
  holders : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize
  a : mldsa.ring.Matrix
  t : Array (Array Std.U32 256#usize) 6#usize

/-- [nunatak_cores::key::Share]
    Source: 'nunatak-cores/src/key.rs' -/
structure key.Share where
  group : key.Group
  me : Std.Usize
  s1 : alloc.vec.Vec (Array Std.U32 256#usize)
  s2 : alloc.vec.Vec (Array Std.U32 256#usize)
  tag : alloc.vec.Vec seed_engine.fq.F
  bit_tag : alloc.vec.Vec seed_engine.k.K
  tags : alloc.vec.Vec seed_engine.fq.F
  bit_tags : alloc.vec.Vec seed_engine.k.K
  sigmas : alloc.vec.Vec seed_engine.fq.F
  own : Array Std.U8 32#usize
  origin : seed_engine.keys.Origin
  setup : Array Std.U8 64#usize

/-- [nunatak_cores::batch::Taken]
    Source: 'nunatak-cores/src/batch.rs' -/
structure batch.Taken where
  nonce : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  core : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  g : alloc.vec.Vec Std.U8
  own : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  bits : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))) 2#usize)
  rids : alloc.vec.Vec (Array Std.U8 64#usize)
  listed : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [nunatak_cores::items::Item]
    Source: 'nunatak-cores/src/items.rs' -/
structure items.Item where
  rid : Array Std.U8 64#usize
  signers : Std.U32
  preparers : Std.U32
  part : Std.Usize
  points : alloc.vec.Vec Std.U32
  bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  g : alloc.vec.Vec Std.U8
  own : alloc.vec.Vec Std.U8

/-- Trait declaration: [nunatak_cores::items::Holds]
    Source: 'nunatak-cores/src/items.rs' -/
structure items.Holds (Self : Type) where
  item : Self → Result items.Item

/-- [nunatak_cores::items::Name]
    Source: 'nunatak-cores/src/items.rs' -/
structure items.Name where
  batch : Array Std.U8 64#usize
  index : Std.Usize

/-- [nunatak_cores::items::Order]
    Source: 'nunatak-cores/src/items.rs' -/
structure items.Order where
  signers : Std.U32
  approvers : Std.U32
  attempts : alloc.vec.Vec (alloc.vec.Vec (Option items.Name))

/-- [nunatak_cores::pool::State]
    Source: 'nunatak-cores/src/pool.rs' -/
@[discriminant isize]
inductive pool.State where
| Free : pool.State
| Locked : pool.State
| Bound : Array Std.U8 64#usize → Std.Usize → pool.State

/-- [nunatak_cores::pool::Held]
    Source: 'nunatak-cores/src/pool.rs' -/
structure pool.Held where
  «name» : items.Name
  item : items.Item
  state : pool.State

/-- [nunatak_cores::circuit::Builder]
    Source: 'nunatak-cores/src/circuit.rs' -/
structure circuit.Builder where
  program : seed_engine.program.Program
  wide : Std.U32

/-- Trait declaration: [nunatak_cores::circuit::Handle]
    Source: 'nunatak-cores/src/circuit.rs' -/
structure circuit.Handle (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self

/-- Trait declaration: [nunatak_cores::circuit::Gates]
    Source: 'nunatak-cores/src/circuit.rs' -/
structure circuit.Gates (Self : Type) (Self_Bits : Type) (Self_Shown : Type)
  where
  coremarkerCopyInst : core.marker.Copy Self_Bits
  HandleInst : circuit.Handle Self_Shown
  ready : Self → Self_Bits → Result Std.Usize
  xor : Self → Self_Bits → Self_Bits → Result (Self_Bits × Self)
  not : Self → Self_Bits → Result (Self_Bits × Self)
  and : Self → Self_Bits → Self_Shown → Result (Self_Bits × Self)
  flip : Self → Self_Bits → Self_Shown → Result (Self_Bits × Self)
  keep : Self → alloc.vec.Vec (Self_Bits × Self_Bits) → Option Self_Bits →
    Result (Self_Bits × Self)

/-- [nunatak_cores::items::Attempt]
    Source: 'nunatak-cores/src/items.rs' -/
structure items.Attempt where
  void : Bool
  difference : alloc.vec.Vec Std.U32
  w : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  zeta : alloc.vec.Vec seed_engine.fq.F
  bit_zeta : alloc.vec.Vec seed_engine.k.K
  shown : (seed_engine.fq.F × seed_engine.k.K)
  mask : alloc.vec.Vec Std.I32
  joint : alloc.vec.Vec Std.U32

/-- [nunatak_cores::items::Made]
    Source: 'nunatak-cores/src/items.rs' -/
structure items.Made where
  digest : Array Std.U8 64#usize
  items : alloc.vec.Vec (Std.Usize × nunatak_cores.items.Item)
  attempts : alloc.vec.Vec nunatak_cores.items.Attempt

/-- [nunatak_cores::batch::Watch]
    Source: 'nunatak-cores/src/batch.rs' -/
structure batch.Watch where
  relay : seed_engine.relay.Relay
  layout : nunatak_cores.layout.Layout
  rid : Array Std.U8 64#usize
  g : alloc.vec.Vec Std.U8
  refused : Bool

/-- [nunatak_cores::items::Seen]
    Source: 'nunatak-cores/src/items.rs' -/
structure items.Seen where
  digest : Array Std.U8 64#usize
  g : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))
  attempts : alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32))

/-- [nunatak_cores::coordinator::Known]
    Source: 'nunatak-cores/src/coordinator.rs' -/
structure coordinator.Known where
  «name» : items.Name
  rid : Array Std.U8 64#usize
  part : Std.Usize
  g : alloc.vec.Vec Std.U8
  state : pool.State

/-- [nunatak_cores::coordinator::Ready]
    Source: 'nunatak-cores/src/coordinator.rs' -/
structure coordinator.Ready where
  batch : Array Std.U8 64#usize
  k : Std.Usize
  names : alloc.vec.Vec items.Name
  difference : alloc.vec.Vec Std.U32

/-- [nunatak_cores::view::View]
    Source: 'nunatak-cores/src/view.rs' -/
structure view.View where
  mu : Array Std.U8 64#usize
  x0 : alloc.vec.Vec Std.U32
  high : alloc.vec.Vec Std.U8
  rest : alloc.vec.Vec Std.I64
  top : alloc.vec.Vec Std.U8
  w1 : Array (Array Std.U32 256#usize) 6#usize
  c_tilde : Array Std.U8 64#usize
  c : Array Std.U32 256#usize
  low : Array (Array Std.U32 256#usize) 6#usize
  psi : Array (Array Std.U32 256#usize) 5#usize

/-- [nunatak_cores::coordinator::Live]
    Source: 'nunatak-cores/src/coordinator.rs' -/
structure coordinator.Live where
  of : coordinator.Ready
  view : nunatak_cores.view.View
  sent : Std.Usize
  common : alloc.vec.Vec Std.U8
  «private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  g : alloc.vec.Vec Std.U8

/-- [nunatak_cores::coordinator::Work]
    Source: 'nunatak-cores/src/coordinator.rs' -/
structure coordinator.Work where
  watch : Option batch.Watch
  order : items.Order
  rid : Array Std.U8 64#usize

/-- [nunatak_cores::coordinator::Counts]
    Source: 'nunatak-cores/src/coordinator.rs' -/
structure coordinator.Counts where
  started : Std.U64
  tried : Std.U64
  blocks : Std.U64
  nonces : Std.U64
  released : Std.U64
  void : Std.U64

/-- [nunatak_cores::coordinator::Turn]
    Source: 'nunatak-cores/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn where
| Send : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.Turn
| Ask : alloc.vec.Vec Std.U8 → coordinator.Turn
| Signed : alloc.vec.Vec Std.U8 → coordinator.Turn
| Empty : coordinator.Turn

/-- [nunatak_cores::view::Limits]
    Source: 'nunatak-cores/src/view.rs' -/
structure view.Limits where
  profile : nunatak_cores.profile.Profile
  ranges : ((alloc.vec.Vec nunatak_cores.profile.Range) × (alloc.vec.Vec nunatak_cores.profile.Range))
  t0 : Array (Array Std.I32 256#usize) 6#usize
  slots : alloc.vec.Vec ((alloc.vec.Vec (Std.Usize × Std.Usize)) ×
    (alloc.vec.Vec Std.U64))
  without : Std.U64

/-- [nunatak_cores::coordinator::Coordinator]
    Source: 'nunatak-cores/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : nunatak_cores.key.Group
  key : mldsa.verify.PublicKey
  terms : seed_engine.keys.Terms
  setup : Array Std.U8 64#usize
  limits : view.Limits
  roles : profile.Roles
  items : alloc.vec.Vec coordinator.Known
  spent : alloc.vec.Vec nunatak_cores.items.Name
  dropped : alloc.vec.Vec nunatak_cores.items.Name
  asked : (Std.Usize × Std.Usize)
  ended : Option ((Array Std.U8 64#usize) × (alloc.vec.Vec nunatak_cores.items.Name))
  ready : alloc.vec.Vec coordinator.Ready
  work : Option coordinator.Work
  mu : Option (Array Std.U8 64#usize)
  current : Option coordinator.Live
  ahead : Option coordinator.Live
  ahead_due : Bool
  closing : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)
  approvers : Std.U32
  approved : Option (Array Std.U8 64#usize)
  macs : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  look_ahead : Bool
  counts : coordinator.Counts

/-- [nunatak_cores::keygen::Layout]
    Source: 'nunatak-cores/src/keygen.rs' -/
structure keygen.Layout where
  trits : (seed_engine.program.Wire × seed_engine.program.Wire ×
    seed_engine.program.Public)
  tags : alloc.vec.Vec (seed_engine.program.Wire × (alloc.vec.Vec
    seed_engine.program.Wire))
  scaled : seed_engine.program.Wire
  sigmas : alloc.vec.Vec seed_engine.program.Wire
  rho : seed_engine.program.Public
  t : (seed_engine.program.Wire × seed_engine.program.Public)

/-- [nunatak_cores::keygen::Keygen]
    Source: 'nunatak-cores/src/keygen.rs' -/
structure keygen.Keygen where
  profile : nunatak_cores.profile.Profile
  terms : seed_engine.keys.Terms
  me : Std.Usize
  setup : Array Std.U8 64#usize
  layout : keygen.Layout
  waiting : Option (seed_engine.name.Salt × seed_engine.program.Plan)
  run : Option seed_engine.run.Run
  fresh : Array Std.U8 32#usize
  s1 : alloc.vec.Vec (Array Std.U32 256#usize)
  s2 : alloc.vec.Vec (Array Std.U32 256#usize)

/-- [nunatak_cores::keygen::sealed::Maker]
    Source: 'nunatak-cores/src/keygen/sealed.rs' -/
structure keygen.sealed.Maker where
  keys : seed_engine.keys.Keys
  work : Option keygen.Keygen

/-- [nunatak_cores::keygen::Host]
    Source: 'nunatak-cores/src/keygen.rs' -/
structure keygen.Host where
  profile : nunatak_cores.profile.Profile
  terms : seed_engine.keys.Terms
  setup : Array Std.U8 64#usize
  layout : keygen.Layout
  plan : Option seed_engine.program.Plan
  relay : Option seed_engine.relay.Relay

/-- [nunatak_cores::party::Approval]
    Source: 'nunatak-cores/src/party.rs' -/
structure party.Approval where
  kid : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize
  message : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize

/-- [nunatak_cores::party::Work]
    Source: 'nunatak-cores/src/party.rs' -/
structure party.Work where
  batch : Option nunatak_cores.batch.Batch
  order : items.Order

/-- [nunatak_cores::pool::Flight]
    Source: 'nunatak-cores/src/pool.rs' -/
structure pool.Flight where
  message : Array Std.U8 64#usize
  view : nunatak_cores.view.View
  d : Array Std.U8 64#usize
  sent : Std.Usize
  waits : Bool
  own : (seed_engine.fq.F × seed_engine.k.K)
  u : alloc.vec.Vec Std.U8

/-- [nunatak_cores::pool::Open]
    Source: 'nunatak-cores/src/pool.rs' -/
structure pool.Open where
  batch : Array Std.U8 64#usize
  k : Std.Usize
  signers : Std.U32
  approvers : Std.U32
  approved : Option (Array Std.U8 64#usize)
  names : alloc.vec.Vec items.Name
  data : items.Attempt
  flight : Option pool.Flight

/-- [nunatak_cores::pool::Pool]
    Source: 'nunatak-cores/src/pool.rs' -/
structure pool.Pool where
  items : alloc.vec.Vec pool.Held
  attempts : alloc.vec.Vec pool.Open

/-- [nunatak_cores::party::Party]
    Source: 'nunatak-cores/src/party.rs' -/
structure party.Party where
  share : key.Share
  keys : seed_engine.keys.Keys
  layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  limits : view.Limits
  salt : Option seed_engine.name.Salt
  last : Option (Array Std.U8 64#usize)
  work : Option party.Work
  pool : nunatak_cores.pool.Pool
  joined : Std.U64
  admitted : alloc.vec.Vec Std.U32

/-- [nunatak_cores::sign::Step]
    Source: 'nunatak-cores/src/sign.rs' -/
structure sign.Step where
  signers : Std.U32
  d : Array Std.U8 64#usize
  number : Std.Usize

end nunatak_cores
