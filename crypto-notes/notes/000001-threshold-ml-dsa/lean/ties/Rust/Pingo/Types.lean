-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.Glaze.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

/-- [pingo::steer::Table]
    Source: 'glaze/shared/src/steer.rs' -/
structure steer.Table where
  first : alloc.vec.Vec (Array Std.U8 768#usize)
  second : alloc.vec.Vec (Array Std.U16 512#usize)
  columns : Array (alloc.vec.Vec (Array Std.U32 256#usize)) 2#usize
  low : alloc.vec.Vec (Array Std.I32 768#usize)
  near : Std.U8
  reach : Std.I32

/-- [pingo::ramp::Ramp]
    Source: 'glaze/shared/src/ramp.rs' -/
structure ramp.Ramp where
  n : Std.Usize
  active : Std.Usize
  numbers : Array Std.U64 11#usize
  lcm : Std.I64
  piece : gauss.Shape
  noise : gauss.Shape

/-- [pingo::params::Row]
    Source: 'glaze/shared/src/params.rs' -/
structure params.Row where
  t : Std.Usize
  n : Std.Usize
  f : Std.Usize
  active : Std.Usize
  dev1 : Std.I64
  dev2 : Std.I64
  b : Std.I64
  level : Std.I64
  chain : Std.Usize

/-- [pingo::params::Derived]
    Source: 'glaze/shared/src/params.rs' -/
structure params.Derived where
  row : params.Row
  b : Std.I64
  low : Std.U16
  high : Std.U16
  far : Std.U16
  half : Std.I128
  tolerance : Std.I128
  extra : Std.U32

/-- [pingo::round::Rounder]
    Source: 'glaze/shared/src/round.rs' -/
structure round.Rounder where
  high : Array Std.I64 212#usize
  low : Array Std.I64 212#usize
  below : Std.U128
  all : Std.U128

/-- [pingo::nonce::Samplers]
    Source: 'glaze/shared/src/nonce.rs' -/
structure nonce.Samplers where
  variances : Array Std.I64 2#usize
  shape : gauss.Shape
  rounder : round.Rounder

/-- [pingo::key::Group]
    Source: 'glaze/shared/src/key.rs' -/
structure key.Group where
  d : params.Derived
  kid : Array Std.U8 64#usize
  «public» : glaze.fips.Public
  fraction : alloc.vec.Vec (Array Std.U32 256#usize)
  steering : steer.Table
  samplers : nonce.Samplers
  ramp : pingo.ramp.Ramp
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  did : Array Std.U8 64#usize

/-- [pingo::engine::Layout]
    Source: 'glaze/shared/src/engine.rs' -/
structure engine.Layout where
  blocks : Std.Usize
  attempts : Std.Usize

/-- [pingo::engine::Relay]
    Source: 'glaze/shared/src/engine.rs' -/
structure engine.Relay where
  row : params.Row
  layout : engine.Layout
  round : Std.Usize
  g : Array Std.U8 64#usize
  shown : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [pingo::engine::Coins]
    Source: 'glaze/shared/src/engine.rs' -/
structure engine.Coins where
  masked : alloc.vec.Vec Std.U16
  digest : Array Std.U8 64#usize

/-- [pingo::coordinator::Coordinator]
    Source: 'glaze/shared/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : alloc.sync.Arc key.Group
  set : alloc.vec.Vec Std.Usize
  layout : engine.Layout
  pid : Array Std.U8 64#usize
  relay : Option engine.Relay
  coins : engine.Coins
  lst : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize

/-- [pingo::coordinator::Committed]
    Source: 'glaze/shared/src/coordinator.rs' -/
structure coordinator.Committed where
  pid : Array Std.U8 64#usize
  b : Std.Usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [pingo::coordinator::Session]
    Source: 'glaze/shared/src/coordinator.rs' -/
structure coordinator.Session where
  block : coordinator.Committed
  mu : Array Std.U8 64#usize
  ct : Array Std.U8 64#usize
  sds : alloc.vec.Vec (Array Std.U8 48#usize)
  call : Option (glaze.steer.Pick × (alloc.vec.Vec Std.U8))
  view : Array Std.U8 64#usize

/-- [pingo::wire::Reader]
    Source: 'glaze/shared/src/wire.rs' -/
structure wire.Reader where
  b : Slice Std.U8
  «at» : Std.Usize

/-- [pingo::Abort]
    Source: 'glaze/shared/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| Refused : Abort
| Test : Abort
| Own : Abort

/-- [pingo::field::Fe]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe := Array Std.U64 4#usize

/-- [pingo::engine::small::Wire]
    Source: 'glaze/shared/src/engine/small.rs' -/
@[reducible]
def _root_.pingo.engine.small.Wire := alloc.vec.Vec Std.U64

/-- [pingo::engine::check::Line]
    Source: 'glaze/shared/src/engine/check.rs' -/
structure engine.check.Line where
  products : alloc.vec.Vec (engine.small.Wire × engine.small.Wire)
  rest : engine.small.Wire

/-- [pingo::engine::check::Vector]
    Source: 'glaze/shared/src/engine/check.rs' -/
structure engine.check.Vector where
  planes : Array (alloc.vec.Vec Std.U32) 8#usize

/-- [pingo::engine::ext::Ext]
    Source: 'glaze/shared/src/engine/ext.rs' -/
@[reducible]
def _root_.pingo.engine.ext.Ext := Array Std.U32 8#usize

/-- [pingo::engine::check::Right]
    Source: 'glaze/shared/src/engine/check.rs' -/
@[discriminant isize]
inductive engine.check.Right where
| Small : alloc.vec.Vec Std.U8 → engine.check.Right
| Wide : engine.check.Vector → engine.check.Right

/-- [pingo::engine::check::Claim]
    Source: 'glaze/shared/src/engine/check.rs' -/
structure engine.check.Claim where
  x : engine.check.Vector
  y : engine.check.Right
  z : engine.ext.Ext

/-- [pingo::engine::circuit::Output]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
structure engine.circuit.Output where
  products : alloc.vec.Vec (engine.small.Wire × engine.small.Wire)
  linear : engine.small.Wire
  out : Option Std.Usize

/-- [pingo::engine::circuit::Circuit]
    Source: 'glaze/shared/src/engine/circuit.rs' -/
structure engine.circuit.Circuit where
  row : params.Row
  far : Std.Usize
  words : Std.Usize
  wires : alloc.vec.Vec engine.small.Wire
  shown : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [pingo::engine::draw::Order]
    Source: 'glaze/shared/src/engine/draw.rs' -/
structure engine.draw.Order where
  sets : alloc.vec.Vec (Array Std.Usize 4#usize)
  weights : alloc.vec.Vec (Array Std.U8 4#usize)

/-- [pingo::seeds::Seeds]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Seeds where
  t : Std.Usize
  f : Std.Usize
  me : Std.Usize
  sets : alloc.vec.Vec Std.U32
  groups : alloc.vec.Vec Std.U64
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)
  weights : alloc.vec.Vec Std.I64
  unscale : field.Fe

/-- [pingo::engine::Parts]
    Source: 'glaze/shared/src/engine.rs' -/
structure engine.Parts where
  d : params.Derived
  set : Slice Std.Usize
  place : Std.Usize
  seeds : pingo.seeds.Seeds
  pairs : Slice (Array Std.U8 32#usize)

/-- [pingo::stream::Four]
    Source: 'glaze/shared/src/stream.rs' -/
structure stream.Four where
  state : Array (Array Std.U64 4#usize) 25#usize
  between : Array (Array Std.U64 4#usize) 25#usize

/-- [pingo::stream::Start]
    Source: 'glaze/shared/src/stream.rs' -/
@[reducible]
def _root_.pingo.stream.Start := Array Std.U64 25#usize

/-- [pingo::engine::draw::Planes]
    Source: 'glaze/shared/src/engine/draw.rs' -/
structure engine.draw.Planes where
  words : Std.Usize
  planes : alloc.vec.Vec Std.U64

/-- [pingo::stream::Label]
    Source: 'glaze/shared/src/stream.rs' -/
@[reducible]
def _root_.pingo.stream.Label := Array Std.U64 25#usize

/-- [pingo::shape::Shape]
    Source: 'glaze/shared/src/shape.rs' -/
structure shape.Shape where
  rest : alloc.vec.Vec (Array Std.I64 256#usize)
  scale : Std.I64
  kappa : Array Std.I64 256#usize
  inverse : Array Std.I128 256#usize
  phi : Array Std.I128 256#usize

/-- [pingo::key::Turn]
    Source: 'glaze/shared/src/key.rs' -/
structure key.Turn where
  share : alloc.vec.Vec (Array Std.U32 256#usize)
  shape : pingo.shape.Shape

/-- [pingo::key::Key]
    Source: 'glaze/shared/src/key.rs' -/
structure key.Key where
  group : alloc.sync.Arc key.Group
  set : alloc.vec.Vec Std.Usize
  place : Std.Usize
  seeds : pingo.seeds.Seeds
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  turns : alloc.vec.Vec (Option key.Turn)

/-- [pingo::engine::Stage]
    Source: 'glaze/shared/src/engine.rs' -/
@[discriminant isize]
inductive engine.Stage where
| Circuit :
  engine.circuit.Circuit →
  alloc.vec.Vec (engine.circuit.Output × engine.small.Wire) →
  alloc.vec.Vec engine.check.Line →
  engine.Stage
| Check : engine.check.Claim → engine.Stage
| Verdict : zeroize.Zeroizing engine.ext.Ext → engine.Stage
| Spent : engine.Stage

/-- [pingo::engine::Engine]
    Source: 'glaze/shared/src/engine.rs' -/
structure engine.Engine where
  layout : engine.Layout
  order : engine.draw.Order
  drawn : engine.draw.Planes
  «at» : Std.Usize
  round : Std.Usize
  g : Array Std.U8 64#usize
  masked : alloc.vec.Vec Std.U16
  stage : engine.Stage

/-- [pingo::engine::Next]
    Source: 'glaze/shared/src/engine.rs' -/
@[discriminant isize]
inductive engine.Next where
| Send : engine.Engine → alloc.vec.Vec Std.U8 → engine.Next
| Pass : engine.Coins → engine.Next

/-- [pingo::wide::Wide]
    Source: 'glaze/shared/src/wide.rs' -/
@[reducible]
def _root_.pingo.wide.Wide := Array Std.U64 4#usize

/-- Trait declaration: [pingo::latent::rotation::Source]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
structure latent.rotation.Source (Self : Type) where
  fill : Self → Array Std.U64 136#usize → Result (Self × (Array Std.U64
    136#usize))

/-- [pingo::latent::rotation::Pairs]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
structure latent.rotation.Pairs (S : Type) where
  source : S
  words : Array Std.U64 136#usize
  values : Array Std.I64 136#usize
  «at» : Std.Usize

/-- [pingo::latent::rotation::Rotation]
    Source: 'glaze/shared/src/latent/rotation.rs' -/
structure latent.rotation.Rotation where
  vectors : alloc.vec.Vec Std.I64
  squares : alloc.vec.Vec Std.I128
  norms : Std.U128

/-- [pingo::latent::Fixed]
    Source: 'glaze/shared/src/latent.rs' -/
structure latent.Fixed where
  direction : alloc.vec.Vec Std.I128
  a : Array Std.I64 257#usize
  u : Std.U64

/-- [pingo::latent::Twist]
    Source: 'glaze/shared/src/latent.rs' -/
structure latent.Twist where
  shift : Std.U64
  rotation : latent.rotation.Rotation

/-- [pingo::names::Roots]
    Source: 'glaze/shared/src/names.rs' -/
structure names.Roots where
  kappa : alloc.vec.Vec (alloc.vec.Vec Std.I128)
  roots : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [pingo::wide::Divisor]
    Source: 'glaze/shared/src/wide.rs' -/
structure wide.Divisor where
  d : Std.U128
  inverse : Std.U128
  lift : Std.U128

/-- [pingo::relation::Statement]
    Source: 'glaze/shared/src/relation.rs' -/
structure relation.Statement where
  «name» : Slice Std.U8
  c : Array Std.I64 256#usize
  rotation : Slice Std.I32
  shift : Std.U64
  sent : Std.U16

/-- [pingo::relation::Witness]
    Source: 'glaze/shared/src/relation.rs' -/
structure relation.Witness where
  a : Array Std.I64 257#usize
  u : Std.U64
  shell : Std.Usize
  radius : Std.I64
  kappa : Array Std.I64 128#usize
  score : Std.I64
  sums : Array Std.U16 13#usize

/-- [pingo::squares::Scan]
    Source: 'glaze/shared/src/squares.rs' -/
structure squares.Scan where
  bits : Std.U32
  tries : Std.Usize

/-- [pingo::relation::Claim]
    Source: 'glaze/shared/src/relation.rs' -/
structure relation.Claim where
  x : alloc.vec.Vec field.Fe
  y : alloc.vec.Vec field.Fe
  z : field.Fe

/-- [pingo::seeds::Batch]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Batch where
  sets : Array Std.Usize 4#usize
  weights : Array Std.I64 4#usize
  live : Array Std.I64 4#usize

/-- [pingo::seeds::Words]
    Source: 'glaze/shared/src/seeds.rs' -/
@[reducible]
def _root_.pingo.seeds.Words := alloc.vec.Vec (Array Std.U64 4#usize)

/-- [pingo::seeds::Sums]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Sums where
  weighed : alloc.vec.Vec Std.I128
  plain : alloc.vec.Vec Std.I128
  limbs : seeds.Words

/-- [pingo::seeds::Room]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Room where
  start : stream.Start
  four : stream.Four
  words : seeds.Words

/-- [pingo::seeds::Points]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Points where
  ints : alloc.vec.Vec field.Fe
  fields : alloc.vec.Vec field.Fe

/-- [pingo::seeds::Known]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Known where
  ints : alloc.vec.Vec Std.I128
  fields : alloc.vec.Vec field.Fe
  points : seeds.Points

/-- [pingo::seeds::Locks]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Locks where
  keys : alloc.vec.Vec field.Fe
  blinds : alloc.vec.Vec field.Fe
  own : Option field.Fe

/-- [pingo::session::Early]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Early where
  seed : zeroize.Zeroizing (Array Std.U8 32#usize)
  mask : seeds.Known
  nodes : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [pingo::session::Drawn]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Drawn where
  fixed : alloc.vec.Vec latent.Fixed
  salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  void : alloc.vec.Vec Bool
  latents : alloc.vec.Vec glaze.latent.Latent
  nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))
  sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize))
  sd : zeroize.Zeroizing (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize

/-- [pingo::session::Bound]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Bound where
  ct : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [pingo::session::Scored]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Scored where
  picks : alloc.vec.Vec (Option glaze.steer.Pick)
  scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64)
  sent : alloc.vec.Vec Std.U16

/-- [pingo::session::Proved]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Proved where
  ct : Array Std.U8 64#usize
  k : Std.Usize
  pick : glaze.steer.Pick
  sent : Std.U16
  proof : alloc.vec.Vec Std.U8
  shift : Std.U64
  matrix : alloc.vec.Vec Std.I32
  early : seeds.Known
  late : seeds.Known
  nonce : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))

/-- [pingo::session::Block]
    Source: 'glaze/shared/src/session.rs' -/
@[discriminant isize]
inductive session.Block where
| Idle : session.Block
| Approved : Array Std.U8 64#usize → session.Block
| Rooted : session.Early → session.Block
| Committed : session.Early → session.Drawn → session.Block
| Bound : session.Early → session.Drawn → session.Bound → session.Block
| Scored :
  session.Early →
  session.Drawn →
  Array Std.U8 64#usize →
  session.Scored →
  session.Block
| Proved : session.Proved → session.Block
| Used : session.Block

/-- [pingo::session::Rooted]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Rooted where
  pid : Array Std.U8 64#usize
  coins : engine.Coins
  kappa : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))
  blocks : alloc.vec.Vec session.Block
  ahead : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec field.Fe))

/-- [pingo::session::Ready]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Ready where
  tr : Array Std.U8 64#usize
  roots : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [pingo::session::Stage]
    Source: 'glaze/shared/src/session.rs' -/
@[discriminant isize]
inductive session.Stage where
| Named : alloc.vec.Vec Std.U8 → Array Std.U8 32#usize → session.Stage
| Coins : Array Std.U8 64#usize → engine.Engine → session.Stage
| Rooted : session.Rooted → alloc.vec.Vec Std.U8 → session.Stage
| Tossed :
  session.Rooted →
  Array Std.U8 64#usize →
  field.Fe →
  alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)) →
  session.Stage
| Ready : session.Rooted → session.Ready → session.Stage
| Ended : session.Stage

/-- [pingo::session::Approval]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Approval where
  did : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  set : alloc.vec.Vec Std.Usize
  party : Std.Usize
  ctx : alloc.vec.Vec Std.U8
  message : alloc.vec.Vec Std.U8

/-- [pingo::session::Pool]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Pool where
  key : alloc.sync.Arc pingo.key.Key
  layout : engine.Layout
  stage : session.Stage

/-- [pingo::session::Proof]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Proof where
  salt : Array Std.U8 32#usize
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  masked : alloc.vec.Vec Std.I128
  folding : Array field.Fe 19#usize

/-- [pingo::session::Call]
    Source: 'glaze/shared/src/session.rs' -/
structure session.Call where
  b : Std.Usize
  k : Std.Usize
  ct : Array Std.U8 64#usize
  hash : Array Std.U8 48#usize
  c : Array Std.I64 256#usize
  scores : alloc.vec.Vec Std.U16
  ahead : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec field.Fe))

end pingo
