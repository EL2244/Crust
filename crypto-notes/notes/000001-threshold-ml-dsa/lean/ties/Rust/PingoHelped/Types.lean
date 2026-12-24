-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.Glaze.Funs
import Rust.Pingo.Funs
import Rust.PingoKeys.Funs
import Rust.PingoParts.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

/-- [pingo::engine::Replies]
    Source: 'glaze/shared/src/engine.rs' -/
@[discriminant isize]
inductive pingo.engine.Replies where
| All : alloc.vec.Vec Std.U8 → pingo.engine.Replies
| Last :
  alloc.vec.Vec (alloc.vec.Vec Std.U8) →
  pingo.engine.Coins →
  pingo.engine.Replies

/-- [glaze_helped::rows::Estimate]
    Source: 'glaze/helped/src/rows.rs' -/
structure rows.Estimate where
  size : Std.Usize
  noise : Array Std.U64 2#usize
  beta : Array Std.I64 7#usize

/-- [glaze_helped::rows::Kind]
    Source: 'glaze/helped/src/rows.rs' -/
@[discriminant isize]
inductive rows.Kind where
| Ramp : rows.Kind
| Teams : rows.Kind
| Triangle : rows.Kind

/-- [glaze_helped::rows::Row]
    Source: 'glaze/helped/src/rows.rs' -/
structure rows.Row where
  base : pingo.params.Row
  kind : rows.Kind
  stock : Bool
  piece : Array Std.U64 2#usize
  estimates : Array rows.Estimate 3#usize
  cell : Std.U32
  dealt : Bool

/-- [glaze_helped::rows::Plan]
    Source: 'glaze/helped/src/rows.rs' -/
structure rows.Plan where
  row : rows.Row
  approvers : Std.Usize
  closed : Bool
  lists : alloc.vec.Vec Std.U64
  receivers : Std.Usize
  forms : Std.U8

/-- [glaze_helped::pieces::Laws]
    Source: 'glaze/helped/src/pieces.rs' -/
structure pieces.Laws where
  piece : Option gauss.Shape
  noises : alloc.vec.Vec gauss.Shape

/-- [glaze_helped::nonce::Samplers]
    Source: 'glaze/helped/src/nonce.rs' -/
structure nonce.Samplers where
  variances : Array Std.I64 2#usize
  inverse : Std.U64
  shape : gauss.Shape
  rounder : pingo.round.Rounder

/-- [glaze_helped::key::Group]
    Source: 'glaze/helped/src/key.rs' -/
structure key.Group where
  plan : rows.Plan
  d : pingo.params.Derived
  kid : Array Std.U8 64#usize
  «public» : glaze.fips.Public
  fraction : alloc.vec.Vec (Array Std.U32 256#usize)
  steering : pingo.steer.Table
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  did : Array Std.U8 64#usize
  engine : pingo.params.Derived
  samplers : nonce.Samplers
  laws : pieces.Laws

/-- [glaze_helped::coordinator::Coordinator]
    Source: 'glaze/helped/src/coordinator.rs' -/
structure coordinator.Coordinator where
  group : alloc.sync.Arc key.Group
  order : alloc.vec.Vec Std.Usize
  request : alloc.vec.Vec Std.U8
  layout : pingo.engine.Layout
  pid : Array Std.U8 64#usize
  relay : Option pingo.engine.Relay
  coins : pingo.engine.Coins
  lst : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize

/-- [glaze_helped::coordinator::Committed]
    Source: 'glaze/helped/src/coordinator.rs' -/
structure coordinator.Committed where
  pid : Array Std.U8 64#usize
  b : Std.Usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [glaze_helped::coordinator::Session]
    Source: 'glaze/helped/src/coordinator.rs' -/
structure coordinator.Session where
  block : coordinator.Committed
  approvers : Std.U64
  mu : Array Std.U8 64#usize
  ct : Array Std.U8 64#usize
  sds : alloc.vec.Vec (Array Std.U8 48#usize)
  call : Option (glaze.steer.Pick × (alloc.vec.Vec Std.U8))
  view : Array Std.U8 64#usize

/-- [glaze_helped::coordinator::After]
    Source: 'glaze/helped/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.After where
| Coins : alloc.vec.Vec Std.U8 → coordinator.After
| Roots : alloc.vec.Vec (alloc.vec.Vec Std.U8) → coordinator.After

/-- [glaze_helped::key::Turn]
    Source: 'glaze/helped/src/key.rs' -/
structure key.Turn where
  share : alloc.vec.Vec (Array Std.U32 256#usize)
  shape : pingo.shape.Shape

/-- [glaze_helped::key::Key]
    Source: 'glaze/helped/src/key.rs' -/
structure key.Key where
  group : alloc.sync.Arc key.Group
  set : alloc.vec.Vec Std.Usize
  active : alloc.vec.Vec Std.Usize
  order : alloc.vec.Vec Std.Usize
  place : Std.Usize
  seeds : pingo.seeds.Seeds
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  links : alloc.vec.Vec (Array Std.U8 32#usize)
  turns : alloc.vec.Vec (Option key.Turn)

/-- [glaze_helped::session::Early]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Early where
  seed : zeroize.Zeroizing (Array Std.U8 32#usize)
  mask : pingo.seeds.Known
  nodes : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [glaze_helped::session::Drawn]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Drawn where
  fixed : alloc.vec.Vec pingo.latent.Fixed
  salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  void : alloc.vec.Vec Bool
  latents : alloc.vec.Vec glaze.latent.Latent
  nonces : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32
    256#usize)))
  sums : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U16 13#usize))
  sd : zeroize.Zeroizing (Array Std.U8 48#usize)
  cm : Array Std.U8 64#usize

/-- [glaze_helped::session::Bound]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Bound where
  ct : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  cms : alloc.vec.Vec Std.U8
  padded : alloc.vec.Vec Std.U8

/-- [glaze_helped::session::Scored]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Scored where
  picks : alloc.vec.Vec (Option glaze.steer.Pick)
  scores : zeroize.Zeroizing (alloc.vec.Vec Std.I64)
  sent : alloc.vec.Vec Std.U16

/-- [glaze_helped::session::Proved]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Proved where
  ct : Array Std.U8 64#usize
  k : Std.Usize
  pick : glaze.steer.Pick
  sent : Std.U16
  proof : alloc.vec.Vec Std.U8
  shift : Std.U64
  matrix : alloc.vec.Vec Std.I32
  early : pingo.seeds.Known
  late : pingo.seeds.Known
  nonce : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))

/-- [glaze_helped::session::Block]
    Source: 'glaze/helped/src/session.rs' -/
@[discriminant isize]
inductive session.Block where
| Idle : session.Block
| Gated : Array Std.U8 64#usize → session.Block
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

/-- [glaze_helped::session::Rooted]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Rooted where
  pid : Array Std.U8 64#usize
  coins : pingo.engine.Coins
  kappa : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))
  blocks : alloc.vec.Vec session.Block
  ahead : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))

/-- [glaze_helped::session::Ready]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Ready where
  tr : Array Std.U8 64#usize
  roots : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [glaze_helped::session::Stage]
    Source: 'glaze/helped/src/session.rs' -/
@[discriminant isize]
inductive session.Stage where
| Named : alloc.vec.Vec Std.U8 → Array Std.U8 32#usize → session.Stage
| Coins : Array Std.U8 64#usize → pingo.engine.Engine → session.Stage
| Rooted : session.Rooted → alloc.vec.Vec Std.U8 → session.Stage
| Tossed :
  session.Rooted →
  Array Std.U8 64#usize →
  pingo.field.Fe →
  alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize)) →
  session.Stage
| Ready : session.Rooted → session.Ready → session.Stage
| Ended : session.Stage

/-- [glaze_helped::session::Approval]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Approval where
  did : Array Std.U8 64#usize
  kid : Array Std.U8 64#usize
  set : alloc.vec.Vec Std.Usize
  party : Std.Usize
  ctx : alloc.vec.Vec Std.U8
  message : alloc.vec.Vec Std.U8

/-- [glaze_helped::session::Pool]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Pool where
  key : alloc.sync.Arc glaze_helped.key.Key
  layout : pingo.engine.Layout
  stage : session.Stage

/-- [glaze_helped::session::Proof]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Proof where
  salt : Array Std.U8 32#usize
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  masked : alloc.vec.Vec Std.I128
  folding : Array pingo.field.Fe 19#usize

/-- [glaze_helped::session::Call]
    Source: 'glaze/helped/src/session.rs' -/
structure session.Call where
  b : Std.Usize
  k : Std.Usize
  ct : Array Std.U8 64#usize
  hash : Array Std.U8 48#usize
  c : Array Std.I64 256#usize
  scores : alloc.vec.Vec Std.U16
  ahead : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec pingo.field.Fe))

end glaze_helped
