-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinCore.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

/-- [moulin_majority::wire::Route]
    Source: 'moulin/majority/src/wire.rs' -/
@[discriminant isize]
inductive wire.Route where
| List : wire.Route
| Echo : wire.Route
| Sum : wire.Route
| Hand : wire.Route
| Spread : wire.Route
| Tell : wire.Route
| Word : wire.Route
| Give : wire.Route

/-- [moulin_majority::wire::Field]
    Source: 'moulin/majority/src/wire.rs' -/
structure wire.Field where
  route : wire.Route
  «name» : alloc.vec.Vec Std.U8
  «from» : alloc.vec.Vec Std.Usize
  entry : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)
  «to» : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  given : alloc.vec.Vec (alloc.vec.Vec moulin_core.pack.Vector)

/-- [moulin_majority::group::Kind]
    Source: 'moulin/majority/src/group.rs' -/
@[discriminant isize [1,2,3,4]]
inductive group.Kind where
| KeyGen : group.Kind
| Plain : group.Kind
| Reshare : group.Kind
| Packed : group.Kind

/-- [moulin_majority::group::Group]
    Source: 'moulin/majority/src/group.rs' -/
structure group.Group where
  kind : group.Kind
  old : alloc.vec.Vec Std.U8
  new : Std.Usize
  f : Std.Usize
  new_f : Std.Usize
  k : Std.Usize
  holders : alloc.vec.Vec Std.Usize
  joining : alloc.vec.Vec Std.U8

/-- [moulin_majority::channel::Channel]
    Source: 'moulin/majority/src/channel.rs' -/
structure channel.Channel where
  group : moulin_majority.group.Group
  me : Std.Usize
  session : Array Std.U8 64#usize
  view : Array Std.U8 64#usize
  round : Std.Usize
  pair_keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  tail : alloc.vec.Vec Std.U8
  session_keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  fields : alloc.vec.Vec wire.Field
  listed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))

/-- [moulin_majority::wire::Cut]
    Source: 'moulin/majority/src/wire.rs' -/
structure wire.Cut where
  bytes : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  starts : alloc.vec.Vec Std.Usize

/-- [moulin_majority::wire::Landed]
    Source: 'moulin/majority/src/wire.rs' -/
structure wire.Landed where
  fields : alloc.vec.Vec wire.Field
  common : wire.Cut
  «private» : wire.Cut

/-- [moulin_majority::Abort]
    Source: 'moulin/majority/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Task : Abort
| OutOfTurn : Abort
| Malformed : Abort
| OwnEntryChanged : Abort
| Complaint : Std.U8 → Abort
| FalseTag : Abort
| Missing : Abort
| NoSquare : Abort
| NoBit : Abort
| BadCoin : Abort
| Inconsistent : Abort
| FalseRelation : Abort
| Spent : Abort
| Retry : Abort

/-- [moulin_majority::committee::Task]
    Source: 'moulin/majority/src/committee.rs' -/
structure committee.Task where
  group : moulin_majority.group.Group
  attempts : Std.Usize
  extra : Array Std.Usize 2#usize
  audits : Std.Usize
  params : moulin_core.params.Params
  sealed : Bool
  parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [moulin_majority::relations::Relations]
    Source: 'moulin/majority/src/relations.rs' -/
structure relations.Relations where
  x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  products : alloc.vec.Vec Std.U8
  rest : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  sum : moulin_core.secret.Secret (Array Std.U128 1#usize)
  count : Std.U8
  waiting : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)

/-- [moulin_majority::coins::Work]
    Source: 'moulin/majority/src/coins.rs' -/
structure coins.Work where
  plain : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  next : Std.Usize
  relations : moulin_majority.relations.Relations

/-- [moulin_majority::coins::Comparisons]
    Source: 'moulin/majority/src/coins.rs' -/
structure coins.Comparisons where
  less : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  equal : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  lengths : alloc.vec.Vec Std.Usize

/-- [moulin_majority::coins::Coins]
    Source: 'moulin/majority/src/coins.rs' -/
structure coins.Coins where
  bits : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  bounds : Array Std.U64 13#usize
  tests : coins.Comparisons
  sets : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)

/-- [moulin_majority::committee::Form]
    Source: 'moulin/majority/src/committee.rs' -/
structure committee.Form where
  header : Std.Usize
  context : Std.Usize
  f : Std.Usize
  version : alloc.vec.Vec Std.U8
  held : Array Std.Usize 2#usize
  key_extra : Array (Array Std.Usize 2#usize) 2#usize

/-- [moulin_majority::committee::Committee]
    Source: 'moulin/majority/src/committee.rs' -/
structure committee.Committee where
  bytes : alloc.vec.Vec Std.U8
  form : committee.Form

/-- [moulin_majority::committee::Shared]
    Source: 'moulin/majority/src/committee.rs' -/
structure committee.Shared where
  «name» : Array Std.U8 64#usize
  committee : moulin_majority.committee.Committee
  key : moulin_core.fips.PublicKey

/-- [moulin_majority::committee::Share]
    Source: 'moulin/majority/src/committee.rs' -/
structure committee.Share where
  «public» : committee.Shared
  index : Std.U8
  mod_p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  pair_keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_majority::wire::Reply]
    Source: 'moulin/majority/src/wire.rs' -/
structure wire.Reply where
  common : alloc.vec.Vec Std.U8
  «private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [moulin_majority::coordinator::Turn]
    Source: 'moulin/majority/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Turn (T : Type) where
| Reply : wire.Reply → coordinator.Turn T
| Done : T → wire.Reply → coordinator.Turn T

/-- [moulin_majority::decode::Column]
    Source: 'moulin/majority/src/decode.rs' -/
@[discriminant isize]
inductive decode.Column where
| P : alloc.vec.Vec moulin_core.field.Fp → decode.Column
| Q : alloc.vec.Vec moulin_core.field.Fq → decode.Column

/-- [moulin_majority::decode::Misfit]
    Source: 'moulin/majority/src/decode.rs' -/
structure decode.Misfit where
  parties : alloc.vec.Vec Std.U8
  degree : Std.Usize
  values : alloc.vec.Vec decode.Column

/-- [moulin_majority::select::Findings]
    Source: 'moulin/majority/src/select.rs' -/
structure select.Findings where
  cheaters : alloc.vec.Vec Std.U8
  disputes : alloc.vec.Vec (Std.U8 × Std.U8)
  silent : alloc.vec.Vec Std.U8
  misfit : Option decode.Misfit

/-- [moulin_majority::coordinator::Failure]
    Source: 'moulin/majority/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Failure where
| Found : select.Findings → coordinator.Failure
| Disclose : coordinator.Failure
| Abort : Abort → coordinator.Failure

/-- [moulin_majority::prepare::Made]
    Source: 'moulin/majority/src/prepare.rs' -/
structure prepare.Made where
  image : alloc.vec.Vec moulin_core.field.Fq
  told : alloc.vec.Vec moulin_core.field.Fp
  nonce : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  correlation : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  coin : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mask_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)

/-- [moulin_majority::prepare::Outputs]
    Source: 'moulin/majority/src/prepare.rs' -/
structure prepare.Outputs where
  mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  attempts : alloc.vec.Vec (Option prepare.Made)
  extra : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))

/-- [moulin_majority::prepare::Stage]
    Source: 'moulin/majority/src/prepare.rs' -/
@[discriminant isize]
inductive prepare.Stage (P : Type) where
| Early : P → prepare.Stage P
| Committed : prepare.Outputs → prepare.Stage P
| Spread :
  prepare.Outputs →
  moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp) →
  prepare.Stage P
| Listed : prepare.Outputs → prepare.Stage P
| Ended : prepare.Stage P

/-- [moulin_majority::rounding::Audit]
    Source: 'moulin/majority/src/rounding.rs' -/
structure rounding.Audit where
  audited : alloc.vec.Vec Std.Usize
  live : alloc.vec.Vec Std.Usize
  rows : alloc.vec.Vec Std.U8

/-- [moulin_majority::rounding::Dithers]
    Source: 'moulin/majority/src/rounding.rs' -/
structure rounding.Dithers where
  session : Array Std.U8 64#usize
  salt : alloc.vec.Vec Std.U8
  widths : Array moulin_core.gauss.widths.Gaussian 2#usize

/-- [moulin_majority::prepare::Early]
    Source: 'moulin/majority/src/prepare.rs' -/
structure prepare.Early where
  ch : channel.Channel
  task : committee.Task
  params : moulin_core.params.Params
  seeds : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  dithers : rounding.Dithers
  audit : rounding.Audit

/-- [moulin_majority::prepare::Prepare]
    Source: 'moulin/majority/src/prepare.rs' -/
structure prepare.Prepare (P : Type) where
  early : prepare.Early
  key : moulin_core.fips.PublicKey
  share : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  share_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  late : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  draw : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  stage : prepare.Stage P

/-- [moulin_majority::packed::layout::Layout]
    Source: 'moulin/majority/src/packed/layout.rs' -/
structure packed.layout.Layout where
  k : Std.Usize
  d : Std.Usize
  c : Std.Usize
  groups : Std.Usize
  b : Std.Usize
  width : Std.Usize
  roots : Std.Usize
  mixing : Std.Usize
  tied : Std.Usize
  candidates : Std.Usize
  pieces : Array Std.Usize 2#usize
  counts : Array Std.Usize 3#usize

/-- [moulin_majority::packed::desk::Desk]
    Source: 'moulin/majority/src/packed/desk.rs' -/
structure packed.desk.Desk where
  layout : Option packed.layout.Layout
  covers : alloc.vec.Vec moulin_core.field.Fp
  nonces : alloc.vec.Vec moulin_core.field.Fq

/-- [moulin_majority::coordinator::Preparing]
    Source: 'moulin/majority/src/coordinator.rs' -/
structure coordinator.Preparing (P : Type) where
  task : committee.Task
  on : committee.Shared
  follower : prepare.Prepare P
  strings : Array (Array Std.U8 64#usize) 2#usize
  nonces : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  seeds : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  commitments : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  digests : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))
  replies : alloc.vec.Vec wire.Reply
  rounded : alloc.vec.Vec moulin_core.field.Fq
  desk : packed.desk.Desk
  due : alloc.vec.Vec Std.U8
  ended : Bool

/-- [moulin_majority::extension::Ext]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext (F : Type) (N : Std.Usize) := Array F N

/-- [moulin_majority::relations::Claim]
    Source: 'moulin/majority/src/relations.rs' -/
structure relations.Claim where
  x : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  products : alloc.vec.Vec Std.U8
  first : extension.Ext moulin_core.field.Fp 8#usize
  r : extension.Ext moulin_core.field.Fp 8#usize
  tail : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))
  z : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
    8#usize) 1#usize)

/-- [moulin_majority::engine::Sizes]
    Source: 'moulin/majority/src/engine.rs' -/
structure engine.Sizes where
  signs : Std.Usize
  masks : Std.Usize
  kept : Array Std.Usize 2#usize
  first : Std.Usize
  products : Std.Usize

/-- [moulin_majority::engine::Engine]
    Source: 'moulin/majority/src/engine.rs' -/
structure engine.Engine where
  sizes : engine.Sizes
  own : Array ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
    × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) 2#usize
  work : coins.Work
  plain_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  kept : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  next_kept : Std.Usize
  claim : Option relations.Claim
  folded : Array (moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))) 2#usize
  z : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
    8#usize) 1#usize)
  h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))
  fits : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize

/-- [moulin_majority::plain::Plain]
    Source: 'moulin/majority/src/plain.rs' -/
structure plain.Plain where
  engine : moulin_majority.engine.Engine
  signs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  coins : moulin_majority.coins.Coins
  images : alloc.vec.Vec moulin_core.field.Fq
  nonces : alloc.vec.Vec moulin_core.field.Fp
  correlations : alloc.vec.Vec moulin_core.field.Fp
  outputs : prepare.Outputs

/-- [moulin_majority::packed::verify::Part]
    Source: 'moulin/majority/src/packed/verify.rs' -/
structure packed.verify.Part where
  claim : relations.Claim
  «at» : Std.Usize
  wide : alloc.vec.Vec (extension.Ext moulin_core.field.Fp 8#usize)

/-- [moulin_majority::packed::Packed]
    Source: 'moulin/majority/src/packed/mod.rs' -/
structure packed.Packed where
  l : packed.layout.Layout
  work : moulin_majority.coins.Work
  given : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  kept_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  given_kept : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  covers : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  sums : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mixed : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  coins : moulin_majority.coins.Coins
  nonces : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  second : relations.Relations
  correlations : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  images : alloc.vec.Vec moulin_core.field.Fq
  outputs : prepare.Outputs
  sigma : extension.Ext moulin_core.field.Fp 8#usize
  parts : alloc.vec.Vec packed.verify.Part
  folded : alloc.vec.Vec (Array (moulin_core.secret.Secret (alloc.vec.Vec
    (extension.Ext moulin_core.field.Fp 8#usize))) 2#usize)
  z : moulin_core.secret.Secret (Array (extension.Ext moulin_core.field.Fp
    8#usize) 1#usize)
  h : moulin_core.secret.Secret (alloc.vec.Vec (extension.Ext
    moulin_core.field.Fp 8#usize))
  fits : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) 2#usize

/-- [moulin_majority::prepare::Either]
    Source: 'moulin/majority/src/prepare.rs' -/
@[discriminant isize]
inductive prepare.Either where
| Plain : plain.Plain → prepare.Either
| Packed : packed.Packed → prepare.Either

/-- [moulin_majority::deal::Deal]
    Source: 'moulin/majority/src/deal.rs' -/
structure deal.Deal where
  kept : Bool
  counts : Array Std.Usize 2#usize

/-- [moulin_majority::relations::Reader]
    Source: 'moulin/majority/src/relations.rs' -/
structure relations.Reader where
  place : Std.Usize
  relation : Std.Usize
  left : Std.Usize
  weight : extension.Ext moulin_core.field.Fp 8#usize
  scale : extension.Ext moulin_core.field.Fp 8#usize

/-- Trait declaration: [moulin_majority::prepare::Program]
    Source: 'moulin/majority/src/prepare.rs' -/
structure prepare.Program (Self : Type) where
  new : committee.Task → Result Self
  step : Self → prepare.Early → wire.Landed → Result ((core.result.Result
    (Option ((alloc.vec.Vec wire.Field) × (alloc.vec.Vec
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))) Abort) × Self)
  outputs : Self → Result prepare.Outputs

/-- [moulin_majority::sign::Attempt]
    Source: 'moulin/majority/src/sign.rs' -/
structure sign.Attempt where
  image : alloc.vec.Vec moulin_core.field.Fq
  «public» : alloc.vec.Vec moulin_core.field.Fq
  statistic : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  coin : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)

/-- [moulin_majority::sign::Batch]
    Source: 'moulin/majority/src/sign.rs' -/
structure sign.Batch where
  ch : channel.Channel
  key : moulin_core.fips.PublicKey
  table : moulin_core.pick.OffsetTable
  params : moulin_core.params.Params
  difference : alloc.vec.Vec moulin_core.field.Fp
  gram : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  s1 : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  attempts : alloc.vec.Vec (Option sign.Attempt)
  extra : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))

/-- [moulin_majority::Step]
    Source: 'moulin/majority/src/lib.rs' -/
@[discriminant isize]
inductive Step (T : Type) where
| Send : alloc.vec.Vec Std.U8 → Step T
| Done : T → alloc.vec.Vec Std.U8 → Step T

/-- [moulin_majority::sign::Signing]
    Source: 'moulin/majority/src/sign.rs' -/
structure sign.Signing where
  ch : channel.Channel
  mu : Array Std.U8 64#usize
  live : alloc.vec.Vec (Option sign.Attempt)
  picks : alloc.vec.Vec (Option moulin_core.pick.Pick)
  own : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)

/-- [moulin_majority::coordinator::Online]
    Source: 'moulin/majority/src/coordinator.rs' -/
structure coordinator.Online where
  follower : sign.Signing
  set : alloc.vec.Vec Std.U8
  due : alloc.vec.Vec Std.U8
  ended : Bool

/-- [moulin_majority::sign::Spent]
    Source: 'moulin/majority/src/sign.rs' -/
structure sign.Spent where
  ch : channel.Channel
  numbers : alloc.vec.Vec Std.U8
  live : alloc.vec.Vec (Option sign.Attempt)
  mu : Array Std.U8 64#usize

/-- [moulin_majority::pairs::Greeting]
    Source: 'moulin/majority/src/pairs.rs' -/
structure pairs.Greeting where
  kem_seed : moulin_core.secret.Secret (Array Std.U8 64#usize)
  sent : alloc.vec.Vec Std.U8
  secrets : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_majority::reshare::Reshare]
    Source: 'moulin/majority/src/reshare.rs' -/
structure reshare.Reshare where
  ch : channel.Channel
  task : committee.Task
  next : committee.Shared
  greeting : pairs.Greeting
  own : Array ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
    × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq))) 2#usize
  held : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  coins : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  sums : ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq))

/-- [moulin_majority::key::Program]
    Source: 'moulin/majority/src/key.rs' -/
structure key.Program where
  bits : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  squares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  pairs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  tested : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  tests : coins.Comparisons

/-- [moulin_majority::key::Opened]
    Source: 'moulin/majority/src/key.rs' -/
structure key.Opened where
  good : Array Std.Usize 2#usize
  masked : alloc.vec.Vec moulin_core.field.Fp

/-- [moulin_majority::keygen::KeyGen]
    Source: 'moulin/majority/src/keygen.rs' -/
structure keygen.KeyGen where
  ch : channel.Channel
  task : moulin_majority.committee.Task
  committee : moulin_majority.committee.Committee
  greeting : pairs.Greeting
  engine : moulin_majority.engine.Engine
  program : key.Program
  opened : key.Opened
  tied : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  gram : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  bits : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  masks_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  extra : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  more : ((moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)))
  sums : ((alloc.vec.Vec moulin_core.field.Fp) × (alloc.vec.Vec
    moulin_core.field.Fq))
  matrix : Option moulin_core.fips.Matrix
  weights : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  own : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)

/-- [moulin_majority::coordinator::Keying]
    Source: 'moulin/majority/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Keying where
| KeyGen : keygen.KeyGen → coordinator.Keying
| Reshare : reshare.Reshare → coordinator.Keying
| Stored : committee.Shared → channel.Channel → coordinator.Keying
| Ended : coordinator.Keying

/-- [moulin_majority::decode::Verdict]
    Source: 'moulin/majority/src/decode.rs' -/
structure decode.Verdict where
  names : alloc.vec.Vec Std.U8
  misfits : Bool
  suspects : alloc.vec.Vec Std.U8

/-- [moulin_majority::decode::Fit]
    Source: 'moulin/majority/src/decode.rs' -/
structure decode.Fit (F : Type) where
  base : Std.Usize
  weights : alloc.vec.Vec (alloc.vec.Vec F)

/-- [moulin_majority::select::Pick]
    Source: 'moulin/majority/src/select.rs' -/
structure select.Pick where
  parties : alloc.vec.Vec Std.U8
  attempts : Std.Usize
  wide : Bool
  allowed : alloc.vec.Vec Std.U8

/-- [moulin_majority::select::Selector]
    Source: 'moulin/majority/src/select.rs' -/
structure select.Selector where
  n : Std.Usize
  t : Std.Usize
  f : Std.Usize
  attempts : Std.Usize
  failed : Bool
  named : alloc.vec.Vec Std.U8
  pairs : alloc.vec.Vec (Std.U8 × Std.U8)
  queue : alloc.vec.Vec Std.U8
  suspects : alloc.vec.Vec Std.U8
  matched : alloc.vec.Vec (Std.U8 × Std.U8)
  wide : Bool
  stuck : Bool
  bounded : Bool
  work : Std.Usize

/-- [moulin_majority::select::Cover]
    Source: 'moulin/majority/src/select.rs' -/
@[discriminant isize]
inductive select.Cover where
| Found : Std.U128 → select.Cover
| Over : select.Cover
| Unknown : select.Cover

/-- [moulin_majority::select::Best]
    Source: 'moulin/majority/src/select.rs' -/
structure select.Best where
  cover : Std.U128
  found : Bool
  limit : Std.Usize

end moulin_majority
