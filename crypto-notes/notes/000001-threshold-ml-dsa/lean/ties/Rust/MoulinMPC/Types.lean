-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinCore.Funs
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::labels::Echo]
    Source: 'moulin/mpc/src/labels.rs' -/
inductive labels.Echo where
| Toss : Std.U8 → labels.Echo
| FinalCheck : labels.Echo
| SeedCommit : labels.Echo
| SeedOpen : labels.Echo
| KeyCommit : labels.Echo
| KeyOpen : labels.Echo
| ConvertCommit : labels.Echo
| ConvertOpen : labels.Echo
| LoadCommit : labels.Echo
| LoadOpen : labels.Echo
| Weights : labels.Echo
| Handed : labels.Echo
| Stored : labels.Echo
def _root_.moulin_mpc.labels.Echo.read_discriminant (x : labels.Echo) : Std.Isize :=
  match x with
  | labels.Echo.Toss .. => 0#isize
  | labels.Echo.FinalCheck .. => 1#isize
  | labels.Echo.SeedCommit .. => 2#isize
  | labels.Echo.SeedOpen .. => 3#isize
  | labels.Echo.KeyCommit .. => 4#isize
  | labels.Echo.KeyOpen .. => 5#isize
  | labels.Echo.ConvertCommit .. => 6#isize
  | labels.Echo.ConvertOpen .. => 7#isize
  | labels.Echo.LoadCommit .. => 8#isize
  | labels.Echo.LoadOpen .. => 9#isize
  | labels.Echo.Weights .. => 10#isize
  | labels.Echo.Handed .. => 11#isize
  | labels.Echo.Stored .. => 12#isize
instance labels.Echo.discriminant : Discriminant (labels.Echo) Std.Isize := ⟨labels.Echo.read_discriminant⟩

/-- [moulin_mpc::wire::Route]
    Source: 'moulin/mpc/src/wire.rs' -/
inductive wire.Route where
| Listed : wire.Route
| Summed : wire.Route
| Echo : labels.Echo → wire.Route
| Handed : wire.Route
| Products : wire.Route
def _root_.moulin_mpc.wire.Route.read_discriminant (x : wire.Route) : Std.Isize :=
  match x with
  | wire.Route.Listed .. => 0#isize
  | wire.Route.Summed .. => 1#isize
  | wire.Route.Echo .. => 2#isize
  | wire.Route.Handed .. => 3#isize
  | wire.Route.Products .. => 4#isize
instance wire.Route.discriminant : Discriminant (wire.Route) Std.Isize := ⟨wire.Route.read_discriminant⟩

/-- [moulin_mpc::parties::Side]
    Source: 'moulin/mpc/src/parties.rs' -/
inductive parties.Side where
| Signers : parties.Side
| New : parties.Side
| All : parties.Side
def _root_.moulin_mpc.parties.Side.read_discriminant (x : parties.Side) : Std.Isize :=
  match x with
  | parties.Side.Signers .. => 0#isize
  | parties.Side.New .. => 1#isize
  | parties.Side.All .. => 2#isize
instance parties.Side.discriminant : Discriminant (parties.Side) Std.Isize := ⟨parties.Side.read_discriminant⟩

/-- [moulin_mpc::wire::Field]
    Source: 'moulin/mpc/src/wire.rs' -/
structure wire.Field where
  route : wire.Route
  entry : alloc.vec.Vec moulin_core.pack.Vector
  new_entry : alloc.vec.Vec moulin_core.pack.Vector
  «from» : parties.Side
  «to» : parties.Side
  opened : Std.Usize
  held : alloc.vec.Vec Std.Usize

/-- [moulin_mpc::channel::Round]
    Source: 'moulin/mpc/src/channel.rs' -/
structure channel.Round where
  fields : alloc.vec.Vec wire.Field
  data : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [moulin_mpc::task::Kind]
    Source: 'moulin/mpc/src/task.rs' -/
inductive task.Kind where
| KeyGen : task.Kind
| Batch : task.Kind
| Reshare : task.Kind
def _root_.moulin_mpc.task.Kind.read_discriminant (x : task.Kind) : Std.Isize :=
  match x with
  | task.Kind.KeyGen .. => 0#isize
  | task.Kind.Batch .. => 1#isize
  | task.Kind.Reshare .. => 2#isize
instance task.Kind.discriminant : Discriminant (task.Kind) Std.Isize := ⟨task.Kind.read_discriminant⟩

/-- [moulin_mpc::parties::Parties]
    Source: 'moulin/mpc/src/parties.rs' -/
structure parties.Parties where
  kind : task.Kind
  signers : alloc.vec.Vec Std.U8
  new : Std.Usize

/-- [moulin_mpc::channel::Landed]
    Source: 'moulin/mpc/src/channel.rs' -/
structure channel.Landed where
  fields : alloc.vec.Vec wire.Field
  parties : moulin_mpc.parties.Parties
  common : alloc.vec.Vec Std.U8
  «private» : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  common_at : alloc.vec.Vec Std.Usize
  private_at : alloc.vec.Vec Std.Usize
  thin : Bool

/-- [moulin_mpc::task::Task]
    Source: 'moulin/mpc/src/task.rs' -/
structure task.Task where
  design : Array Std.U8 8#usize
  kind : task.Kind
  attempts : Std.U8
  committee : Array Std.U8 64#usize
  signers : alloc.vec.Vec Std.U8
  «name» : Option (Array Std.U8 64#usize)
  resharing : Option (Array (Array Std.U8 64#usize) 2#usize)

/-- [moulin_mpc::channel::Channel]
    Source: 'moulin/mpc/src/channel.rs' -/
structure channel.Channel where
  parties : moulin_mpc.parties.Parties
  place : Std.Usize
  is_party : Bool
  sid : Array Std.U8 64#usize
  digest : Array Std.U8 64#usize
  crs_seed : Option (Array Std.U8 64#usize)
  keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  next : Std.U16
  task : Option moulin_mpc.task.Task
  waiting : Option (alloc.vec.Vec wire.Field)
  own : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [moulin_mpc::error::Abort]
    Source: 'moulin/mpc/src/error.rs' -/
inductive error.Abort where
| Task : error.Abort
| OwnEntry : error.Abort
| Form : error.Abort
| Echo : error.Abort
| Opening : error.Abort
| MacCheck : error.Abort
| OpenedValue : error.Abort
| FewCandidates : error.Abort
| KemKey : error.Abort
| DegreeModP : error.Abort
| KeyRefused : error.Abort
| DegreeModQ : error.Abort
| Request : error.Abort
| JointKey : error.Abort
| Projection : error.Abort
| Response : error.Abort
| Claim : error.Abort
| Link : error.Abort
| Openings : error.Abort
| OwnTerms : error.Abort
| OwnProjection : error.Abort
| OwnResponse : error.Abort
| Draw : error.Abort
| Message : error.Abort
| OutOfTurn : error.Abort
def _root_.moulin_mpc.error.Abort.read_discriminant (x : error.Abort) : Std.Isize :=
  match x with
  | error.Abort.Task .. => 0#isize
  | error.Abort.OwnEntry .. => 1#isize
  | error.Abort.Form .. => 2#isize
  | error.Abort.Echo .. => 3#isize
  | error.Abort.Opening .. => 4#isize
  | error.Abort.MacCheck .. => 5#isize
  | error.Abort.OpenedValue .. => 6#isize
  | error.Abort.FewCandidates .. => 7#isize
  | error.Abort.KemKey .. => 8#isize
  | error.Abort.DegreeModP .. => 9#isize
  | error.Abort.KeyRefused .. => 10#isize
  | error.Abort.DegreeModQ .. => 11#isize
  | error.Abort.Request .. => 12#isize
  | error.Abort.JointKey .. => 13#isize
  | error.Abort.Projection .. => 14#isize
  | error.Abort.Response .. => 15#isize
  | error.Abort.Claim .. => 16#isize
  | error.Abort.Link .. => 17#isize
  | error.Abort.Openings .. => 18#isize
  | error.Abort.OwnTerms .. => 19#isize
  | error.Abort.OwnProjection .. => 20#isize
  | error.Abort.OwnResponse .. => 21#isize
  | error.Abort.Draw .. => 22#isize
  | error.Abort.Message .. => 23#isize
  | error.Abort.OutOfTurn .. => 24#isize
instance error.Abort.discriminant : Discriminant (error.Abort) Std.Isize := ⟨error.Abort.read_discriminant⟩

/-- [moulin_mpc::check::MacCheck]
    Source: 'moulin/mpc/src/check.rs' -/
structure check.MacCheck where
  «open» : labels.Echo
  opening : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  commitments : Option channel.Landed

/-- [moulin_mpc::mac::Rows]
    Source: 'moulin/mpc/src/mac.rs' -/
structure mac.Rows where
  width : Std.Usize
  one : moulin_core.field.Fp
  ties : alloc.vec.Vec moulin_core.field.Fp
  keys : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)
  masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  macs : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.F3)

/-- [moulin_mpc::mac::Opening]
    Source: 'moulin/mpc/src/mac.rs' -/
structure mac.Opening where
  rows : mac.Rows
  factors : alloc.vec.Vec moulin_core.field.F3
  «public» : alloc.vec.Vec moulin_core.field.F3

/-- [moulin_mpc::coins::Coins]
    Source: 'moulin/mpc/src/coins.rs' -/
structure coins.Coins where
  secret : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  string : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  early : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  dither : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  check : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_mpc::coins::Key]
    Source: 'moulin/mpc/src/coins.rs' -/
inductive coins.Key where
| Early : coins.Key
| Dither : coins.Key
| Check : coins.Key
def _root_.moulin_mpc.coins.Key.read_discriminant (x : coins.Key) : Std.Isize :=
  match x with
  | coins.Key.Early .. => 0#isize
  | coins.Key.Dither .. => 1#isize
  | coins.Key.Check .. => 2#isize
instance coins.Key.discriminant : Discriminant (coins.Key) Std.Isize := ⟨coins.Key.read_discriminant⟩

/-- [moulin_mpc::engine::sample::Draws]
    Source: 'moulin/mpc/src/engine/sample.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.sample.Draws := moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_mpc::ring::prime::Modulus]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
inductive ring.prime.Modulus where
| Q1 : ring.prime.Modulus
| Q2 : ring.prime.Modulus
| Q3 : ring.prime.Modulus
| Rest : ring.prime.Modulus
def _root_.moulin_mpc.ring.prime.Modulus.read_discriminant (x : ring.prime.Modulus) : Std.Isize :=
  match x with
  | ring.prime.Modulus.Q1 .. => 0#isize
  | ring.prime.Modulus.Q2 .. => 1#isize
  | ring.prime.Modulus.Q3 .. => 2#isize
  | ring.prime.Modulus.Rest .. => 3#isize
instance ring.prime.Modulus.discriminant : Discriminant (ring.prime.Modulus) Std.Isize := ⟨ring.prime.Modulus.read_discriminant⟩

/-- [moulin_mpc::ring::residues::Residues]
    Source: 'moulin/mpc/src/ring/residues.rs' -/
structure ring.residues.Residues where
  modulus : ring.prime.Modulus
  len : Std.Usize
  rows : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)

/-- [moulin_mpc::crs::Keys]
    Source: 'moulin/mpc/src/crs.rs' -/
structure crs.Keys where
  seed : Option (Array Std.U8 64#usize)
  number : Std.U16
  escrow : ring.residues.Residues

/-- [moulin_mpc::crs::Crs]
    Source: 'moulin/mpc/src/crs.rs' -/
structure crs.Crs where
  a : alloc.vec.Vec ring.residues.Residues
  ka : ring.residues.Residues
  ca : ring.residues.Residues
  cb : ring.residues.Residues
  cm : ring.residues.Residues
  ae : ring.residues.Residues
  keys : alloc.vec.Vec crs.Keys

/-- [moulin_mpc::ring::prime::Prime]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
structure ring.prime.Prime where
  value : Std.U64
  bits : Std.U32
  inverse : Std.U64
  digits : Array Std.U64 4#usize
  square : Std.U64

/-- [moulin_mpc::layout::Layout]
    Source: 'moulin/mpc/src/layout.rs' -/
structure layout.Layout where
  ciphertexts : Std.Usize
  pairs : alloc.vec.Vec (Array Std.Usize 2#usize)
  index : alloc.vec.Vec Std.Usize
  shown : alloc.vec.Vec (core.ops.range.Range Std.Usize)
  before : alloc.vec.Vec Std.Usize
  first : alloc.vec.Vec Std.Usize
  tosses : Std.Usize
  attempts : Std.Usize

/-- [moulin_mpc::toss::Coin]
    Source: 'moulin/mpc/src/toss.rs' -/
structure toss.Coin where
  sid : Array Std.U8 64#usize
  number : Std.U16
  sum : Array Std.U8 64#usize

/-- [moulin_mpc::ring::int192::I192]
    Source: 'moulin/mpc/src/ring/int192.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.int192.I192 := Array Std.U64 3#usize

/-- [moulin_mpc::engine::relations::Challenge]
    Source: 'moulin/mpc/src/engine/relations.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.relations.Challenge := Array Std.I64 128#usize

/-- [moulin_mpc::engine::relations::Fields]
    Source: 'moulin/mpc/src/engine/relations.rs' -/
structure engine.relations.Fields where
  ua : alloc.vec.Vec ring.residues.Residues
  ka : ring.residues.Residues
  kb : ring.residues.Residues
  ub : ring.residues.Residues
  ca : ring.residues.Residues
  cb : ring.residues.Residues
  cm : ring.residues.Residues

/-- [moulin_mpc::engine::relations::Values]
    Source: 'moulin/mpc/src/engine/relations.rs' -/
structure engine.relations.Values where
  sk : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  uk : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  rk : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  ck : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  cn : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  lk : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  bits : Std.U32

/-- [moulin_mpc::engine::project::Links]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.project.Links where
  toss : moulin_mpc.toss.Coin
  projections : alloc.vec.Vec Std.I128
  bw : alloc.vec.Vec ring.residues.Residues

/-- [moulin_mpc::engine::openings::Openings]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.openings.Openings where
  maps : ring.residues.Residues
  «public» : ring.residues.Residues
  totals : alloc.vec.Vec moulin_core.field.Fp

/-- [moulin_mpc::engine::Setting]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
structure engine.Setting where
  seed : Option (Array Std.U8 64#usize)
  layout : moulin_mpc.layout.Layout
  parties : alloc.vec.Vec Std.U8
  place : Std.Usize

/-- [moulin_mpc::engine::lattice::Lattice]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
structure engine.lattice.Lattice where
  setting : engine.Setting
  own : engine.relations.Values
  errors : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize
  e0 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  e1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  phases : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  ym : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)
  committed : ring.residues.Residues
  iv : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)
  os : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  on : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  iv_lk : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)
  iv_fk : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)
  masks : engine.relations.Values
  error_masks : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
    4#usize
  sums : engine.relations.Fields
  ct : alloc.vec.Vec ring.residues.Residues
  ko : ring.residues.Residues
  ms : alloc.vec.Vec Std.I64
  toss : Option moulin_mpc.toss.Coin
  links : Option engine.project.Links
  openings : Option engine.openings.Openings
  challenge : Option engine.relations.Challenge
  claims : alloc.vec.Vec ring.residues.Residues
  moves : alloc.vec.Vec ring.residues.Residues
  claim_moves : alloc.vec.Vec ring.residues.Residues

/-- [moulin_mpc::engine::long::project::Links]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.long.project.Links where
  toss : moulin_mpc.toss.Coin
  projections : alloc.vec.Vec Std.I128
  bw : alloc.vec.Vec ring.residues.Residues

/-- [moulin_mpc::engine::long::openings::Openings]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.long.openings.Openings where
  maps : ring.residues.Residues
  «public» : ring.residues.Residues
  totals : alloc.vec.Vec moulin_core.field.Fp

/-- [moulin_mpc::engine::long::lattice::Lattice]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
structure engine.long.lattice.Lattice where
  setting : engine.Setting
  own : engine.relations.Values
  errors : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize
  e0 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  e1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  phases : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  ym : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)
  committed : ring.residues.Residues
  iv : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)
  os : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  on : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  iv_lk : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)
  iv_fk : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)
  masks : engine.relations.Values
  error_masks : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
    4#usize
  sums : engine.relations.Fields
  ct : alloc.vec.Vec ring.residues.Residues
  ko : ring.residues.Residues
  ms : alloc.vec.Vec Std.I64
  toss : Option moulin_mpc.toss.Coin
  links : Option engine.long.project.Links
  openings : Option engine.long.openings.Openings
  challenge : Option engine.relations.Challenge
  claims : alloc.vec.Vec ring.residues.Residues
  moves : alloc.vec.Vec ring.residues.Residues
  claim_moves : alloc.vec.Vec ring.residues.Residues

/-- [moulin_mpc::engine::params::Chain]
    Source: 'moulin/mpc/src/engine/params.rs' -/
structure engine.params.Chain where
  draws : Std.Usize
  extra : ring.int192.I192

/-- [moulin_mpc::ring::evals::Evals]
    Source: 'moulin/mpc/src/ring/evals.rs' -/
structure ring.evals.Evals where
  degree : Std.Usize
  len : Std.Usize
  primes : Std.Usize
  values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)

/-- [moulin_mpc::ring::residues::Factor]
    Source: 'moulin/mpc/src/ring/residues.rs' -/
structure ring.residues.Factor where
  evals : ring.evals.Evals
  degree : Std.Usize
  columns : Std.Usize
  bits : Std.U32

/-- [moulin_mpc::ring::ntt::Ntt]
    Source: 'moulin/mpc/src/ring/ntt.rs' -/
structure ring.ntt.Ntt where
  prime : Std.U64
  inverse : Std.U64
  roots : Array Std.U64 16384#usize
  quotients : Array Std.U64 16384#usize

/-- [moulin_mpc::ring::evals::Sums]
    Source: 'moulin/mpc/src/ring/evals.rs' -/
structure ring.evals.Sums where
  degree : Std.Usize
  len : Std.Usize
  primes : Std.Usize
  values : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)

/-- [moulin_mpc::engine::project::Matrix]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.project.Matrix where
  streams : alloc.vec.Vec moulin_core.hash.Four
  codes : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize)

/-- [moulin_mpc::engine::project::Pass]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.project.Pass where
  i : Std.Usize
  matrix : engine.project.Matrix
  table : alloc.vec.Vec (Array Std.I64 16#usize)
  degree : Std.Usize
  span : Std.Usize
  weights : alloc.vec.Vec ring.evals.Evals
  sums : alloc.vec.Vec ring.evals.Sums
  passed : Std.Usize

/-- [moulin_mpc::engine::long::project::Matrix]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.long.project.Matrix where
  streams : alloc.vec.Vec moulin_core.hash.Four
  codes : alloc.vec.Vec (Array (Array Std.U8 16#usize) 64#usize)

/-- [moulin_mpc::engine::long::project::Pass]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.long.project.Pass where
  i : Std.Usize
  matrix : engine.long.project.Matrix
  table : alloc.vec.Vec (Array Std.I64 16#usize)
  degree : Std.Usize
  span : Std.Usize
  weights : alloc.vec.Vec ring.evals.Evals
  sums : alloc.vec.Vec ring.evals.Sums
  passed : Std.Usize

/-- [moulin_mpc::engine::params::Interval]
    Source: 'moulin/mpc/src/engine/params.rs' -/
structure engine.params.Interval where
  size : ring.int192.I192
  margin : ring.int192.I192

/-- [moulin_mpc::ring::prime::Garner]
    Source: 'moulin/mpc/src/ring/prime.rs' -/
structure ring.prime.Garner where
  before : Array ring.int192.I192 4#usize
  ratios : Array (Array Std.U64 4#usize) 4#usize
  value : ring.int192.I192

/-- [moulin_mpc::engine::project::Projector]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.project.Projector where
  matrix : engine.project.Matrix
  sums : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)

/-- [moulin_mpc::engine::long::project::Projector]
    Source: 'moulin/mpc/src/engine/project.rs' -/
structure engine.long.project.Projector where
  matrix : engine.long.project.Matrix
  sums : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)

/-- [moulin_mpc::maps::Map]
    Source: 'moulin/mpc/src/maps.rs' -/
inductive maps.Map where
| Ntt : maps.Map
| InverseNtt : maps.Map
| Hadamard : maps.Map
| OneHot : maps.Map
def _root_.moulin_mpc.maps.Map.read_discriminant (x : maps.Map) : Std.Isize :=
  match x with
  | maps.Map.Ntt .. => 0#isize
  | maps.Map.InverseNtt .. => 1#isize
  | maps.Map.Hadamard .. => 2#isize
  | maps.Map.OneHot .. => 3#isize
instance maps.Map.discriminant : Discriminant (maps.Map) Std.Isize := ⟨maps.Map.read_discriminant⟩

/-- [moulin_mpc::program::Kind]
    Source: 'moulin/mpc/src/program.rs' -/
inductive program.Kind where
| Terms : program.Kind
| Lanes : program.Kind
| Mapped : maps.Map → program.Kind
def _root_.moulin_mpc.program.Kind.read_discriminant (x : program.Kind) : Std.Isize :=
  match x with
  | program.Kind.Terms .. => 0#isize
  | program.Kind.Lanes .. => 1#isize
  | program.Kind.Mapped .. => 2#isize
instance program.Kind.discriminant : Discriminant (program.Kind) Std.Isize := ⟨program.Kind.read_discriminant⟩

/-- [moulin_mpc::program::Node]
    Source: 'moulin/mpc/src/program.rs' -/
structure program.Node where
  out : Std.U32
  len : Std.U32
  kind : program.Kind
  first : Std.U32
  count : Std.U32

/-- [moulin_mpc::program::Source]
    Source: 'moulin/mpc/src/program.rs' -/
inductive program.Source where
| Nothing : Std.U32 → Std.U32 → program.Source
| Opened : Std.U32 → Std.U32 → program.Source
| Stored : Std.U32 → Std.U32 → program.Source
def _root_.moulin_mpc.program.Source.read_discriminant (x : program.Source) : Std.Isize :=
  match x with
  | program.Source.Nothing .. => 0#isize
  | program.Source.Opened .. => 1#isize
  | program.Source.Stored .. => 2#isize
instance program.Source.discriminant : Discriminant (program.Source) Std.Isize := ⟨program.Source.read_discriminant⟩

/-- [moulin_mpc::program::Factor]
    Source: 'moulin/mpc/src/program.rs' -/
structure program.Factor where
  scale : moulin_core.field.Fp
  first : program.Source
  second : program.Source

/-- [moulin_mpc::program::Wires]
    Source: 'moulin/mpc/src/program.rs' -/
structure program.Wires where
  «at» : Std.U32
  len : Std.U32
  step : Std.U32
  listed : Std.U32

/-- [moulin_mpc::program::Input]
    Source: 'moulin/mpc/src/program.rs' -/
structure program.Input where
  wires : program.Wires
  factor : program.Factor

/-- [moulin_mpc::program::Wire]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Wire := Std.U32

/-- [moulin_mpc::program::Term]
    Source: 'moulin/mpc/src/program.rs' -/
structure program.Term where
  wire : program.Wire
  factor : moulin_core.field.Fp

/-- [moulin_mpc::program::outside::Outside]
    Source: 'moulin/mpc/src/program/outside.rs' -/
structure program.outside.Outside where
  node : Std.Usize
  input : program.Wires
  map : program.outside.supplied.Supplied

/-- [moulin_mpc::program::Program]
    Source: 'moulin/mpc/src/program.rs' -/
structure program.Program where
  layout : moulin_mpc.layout.Layout
  shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  holds_shares : Bool
  wires : Std.Usize
  nodes : alloc.vec.Vec program.Node
  terms : alloc.vec.Vec program.Term
  inputs : alloc.vec.Vec program.Input
  lists : alloc.vec.Vec program.Wire
  greatest : alloc.vec.Vec Std.U32
  stored : alloc.vec.Vec moulin_core.field.Fp
  opening : alloc.vec.Vec program.Wires
  returned : Std.Usize
  count : Std.Usize
  values : alloc.vec.Vec moulin_core.field.Fp
  waiting : alloc.vec.Vec Std.U32
  floor : Std.Usize
  used : alloc.vec.Vec Std.U64
  outside : alloc.vec.Vec program.outside.Outside

/-- [moulin_mpc::engine::KeyPad]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.KeyPad := ring.residues.Residues

/-- [moulin_mpc::engine::Step]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
inductive engine.Step where
| Upload : engine.Step
| JointKey : engine.Step
| Multiply : engine.Step
| Commit : engine.Step
| Respond : engine.Step
def _root_.moulin_mpc.engine.Step.read_discriminant (x : engine.Step) : Std.Isize :=
  match x with
  | engine.Step.Upload .. => 0#isize
  | engine.Step.JointKey .. => 1#isize
  | engine.Step.Multiply .. => 2#isize
  | engine.Step.Commit .. => 3#isize
  | engine.Step.Respond .. => 4#isize
instance engine.Step.discriminant : Discriminant (engine.Step) Std.Isize := ⟨engine.Step.read_discriminant⟩

/-- Trait declaration: [moulin_mpc::engine::sealed::Sealed]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
structure engine.sealed.Sealed (Self : Type) where

/-- Trait declaration: [moulin_mpc::engine::Engine]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
structure engine.Engine (Self : Type) where
  sealedSealedInst : engine.sealed.Sealed Self
  fields : engine.Step → layout.Layout → Std.Usize → Result (alloc.vec.Vec
    wire.Field)
  upload : crs.Crs → engine.Setting → engine.sample.Draws → Result (Self ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp)))
  joint_key : Self → channel.Landed → Std.Usize → engine.sample.Draws →
    engine.KeyPad → Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Self)
  multiply : Self → crs.Crs → channel.Landed → Std.Usize → toss.Coin →
    engine.sample.Draws → Result ((core.result.Result ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) error.Abort) × Self)
  slots : Std.Usize → Slice Std.U64 → Result (alloc.vec.Vec
    moulin_core.field.Fp)
  projected : Self → channel.Landed → Std.Usize → Result ((core.result.Result
    Unit error.Abort) × Self)
  commit : Self → crs.Crs → toss.Coin → program.Program → engine.sample.Draws →
    Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × Self)
  respond : Self → channel.Landed → Std.Usize → toss.Coin → Result
    ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) error.Abort) ×
    Self)
  check : Self → crs.Crs → channel.Landed → Std.Usize → Result
    (core.result.Result Unit error.Abort)

/-- [moulin_mpc::engine::recent::Recent]
    Source: 'moulin/mpc/src/engine/recent.rs' -/
structure engine.recent.Recent where
  held : alloc.vec.Vec Std.Usize
  used : alloc.vec.Vec Std.Usize
  time : Std.Usize

/-- [moulin_mpc::engine::openings::Side]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.openings.Side where
  a : alloc.vec.Vec ring.evals.Evals
  ct : alloc.vec.Vec ring.evals.Evals
  phase : ring.evals.Evals

/-- [moulin_mpc::engine::openings::Totals]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.openings.Totals where
  recent : engine.recent.Recent
  sides : alloc.vec.Vec engine.openings.Side
  added : alloc.vec.Vec Bool
  digits : alloc.vec.Vec ring.evals.Evals
  limbs : alloc.vec.Vec ring.evals.Evals
  maps : ring.evals.Sums
  singles : alloc.vec.Vec ring.evals.Sums
  paired : alloc.vec.Vec Std.U64
  single : alloc.vec.Vec Std.I128
  own : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)

/-- [moulin_mpc::engine::openings::Lane]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.openings.Lane where
  singles : alloc.vec.Vec (alloc.vec.Vec Std.I64)
  digits : alloc.vec.Vec (alloc.vec.Vec (Array Std.I8 8#usize))
  total : moulin_core.field.Fp

/-- [moulin_mpc::engine::multiply::Side]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
structure engine.multiply.Side where
  a : alloc.vec.Vec ring.evals.Evals
  ct : alloc.vec.Vec ring.evals.Evals
  keyed : alloc.vec.Vec ring.evals.Evals
  phase : ring.evals.Evals

/-- [moulin_mpc::engine::multiply::Pairs]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
structure engine.multiply.Pairs where
  first : Std.U64
  sk : ring.evals.Evals
  w : alloc.vec.Vec ring.evals.Evals
  recent : engine.recent.Recent
  sides : alloc.vec.Vec engine.multiply.Side

/-- [moulin_mpc::engine::long::openings::Side]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.long.openings.Side where
  a : alloc.vec.Vec ring.evals.Evals
  ct : alloc.vec.Vec ring.evals.Evals
  phase : ring.evals.Evals

/-- [moulin_mpc::engine::long::openings::Totals]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.long.openings.Totals where
  recent : engine.recent.Recent
  sides : alloc.vec.Vec engine.long.openings.Side
  added : alloc.vec.Vec Bool
  digits : alloc.vec.Vec ring.evals.Evals
  limbs : alloc.vec.Vec ring.evals.Evals
  maps : ring.evals.Sums
  singles : alloc.vec.Vec ring.evals.Sums
  paired : alloc.vec.Vec Std.U64
  single : alloc.vec.Vec Std.I128
  own : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)

/-- [moulin_mpc::engine::long::openings::Lane]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
structure engine.long.openings.Lane where
  singles : alloc.vec.Vec (alloc.vec.Vec Std.I64)
  digits : alloc.vec.Vec (alloc.vec.Vec (Array Std.I8 8#usize))
  total : moulin_core.field.Fp

/-- [moulin_mpc::engine::long::multiply::Side]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
structure engine.long.multiply.Side where
  a : alloc.vec.Vec ring.evals.Evals
  ct : alloc.vec.Vec ring.evals.Evals
  keyed : alloc.vec.Vec ring.evals.Evals
  phase : ring.evals.Evals

/-- [moulin_mpc::engine::long::multiply::Pairs]
    Source: 'moulin/mpc/src/engine/multiply.rs' -/
structure engine.long.multiply.Pairs where
  first : Std.U64
  sk : ring.evals.Evals
  w : alloc.vec.Vec ring.evals.Evals
  recent : engine.recent.Recent
  sides : alloc.vec.Vec engine.long.multiply.Side

/-- Trait declaration: [moulin_mpc::engine::long::Serves]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
structure engine.long.Serves (Self : Type) where
  EngineInst : engine.Engine Self

/-- [moulin_mpc::program::Stored]
    Source: 'moulin/mpc/src/program.rs' -/
@[reducible]
def _root_.moulin_mpc.program.Stored := Std.U32

/-- [moulin_mpc::gadgets::Signs]
    Source: 'moulin/mpc/src/gadgets.rs' -/
structure gadgets.Signs where
  a : program.Wires
  inverses : program.Stored

/-- [moulin_mpc::program::Opened]
    Source: 'moulin/mpc/src/program.rs' -/
structure program.Opened where
  first : Std.Usize
  step : Std.Usize

/-- [moulin_mpc::gadgets::Segment]
    Source: 'moulin/mpc/src/gadgets.rs' -/
structure gadgets.Segment where
  below : program.Wire
  equal : program.Wire

/-- [moulin_mpc::gadgets::Comparisons]
    Source: 'moulin/mpc/src/gadgets.rs' -/
structure gadgets.Comparisons where
  lists : alloc.vec.Vec (alloc.vec.Vec gadgets.Segment)

/-- [moulin_mpc::gadgets::Masks]
    Source: 'moulin/mpc/src/gadgets.rs' -/
structure gadgets.Masks where
  slots : program.Wires
  used : Std.Usize

/-- [moulin_mpc::gadgets::Noise]
    Source: 'moulin/mpc/src/gadgets.rs' -/
structure gadgets.Noise where
  numbers : alloc.vec.Vec program.Wires
  pairs : alloc.vec.Vec program.Wires
  low_bits : program.Wires
  masks : gadgets.Masks
  comparisons : gadgets.Comparisons
  sets : alloc.vec.Vec program.Wire
  in_range : program.Opened

/-- [moulin_mpc::gadgets::NonceBlock]
    Source: 'moulin/mpc/src/gadgets.rs' -/
structure gadgets.NonceBlock where
  sign : gadgets.Signs
  sign_masks : program.Wires
  product_masks : Array program.Wires 2#usize
  sums : Array program.Wires 3#usize
  product : program.Wires
  nonces : program.Wires

/-- [moulin_mpc::gadgets::Trits]
    Source: 'moulin/mpc/src/gadgets.rs' -/
structure gadgets.Trits where
  a : program.Wires
  squares : program.Wires
  cubes : program.Wires
  opened : program.Opened

/-- [moulin_mpc::gather::Sum]
    Source: 'moulin/mpc/src/gather.rs' -/
structure gather.Sum where
  narrow : alloc.vec.Vec Std.U64
  wide : alloc.vec.Vec Std.U128

/-- [moulin_mpc::gather::Gather]
    Source: 'moulin/mpc/src/gather.rs' -/
structure gather.Gather where
  fields : alloc.vec.Vec wire.Field
  parties : moulin_mpc.parties.Parties
  entries : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  sums : alloc.vec.Vec (alloc.vec.Vec gather.Sum)
  taken : alloc.vec.Vec Bool
  none : alloc.vec.Vec Std.U64

/-- Trait declaration: [moulin_mpc::hash::Words]
    Source: 'moulin/mpc/src/hash.rs' -/
structure hash.Words (Self : Type) where
  four : Self → Result ((Array Std.U64 4#usize) × Self)

/-- [moulin_mpc::mac::Stacks]
    Source: 'moulin/mpc/src/mac.rs' -/
structure mac.Stacks where
  first : alloc.vec.Vec Std.Usize
  masks : alloc.vec.Vec Std.Usize

/-- [moulin_mpc::mac::Placed]
    Source: 'moulin/mpc/src/mac.rs' -/
structure mac.Placed where
  «stacks» : mac.Stacks
  rows : Std.Usize
  masks : Std.Usize
  places : alloc.vec.Vec Std.U32
  starts : alloc.vec.Vec Std.U32
  links : alloc.vec.Vec Std.U32
  carried : alloc.vec.Vec Std.U32

/-- [moulin_mpc::toss::Tosses]
    Source: 'moulin/mpc/src/toss.rs' -/
structure toss.Tosses where
  first : Std.U8
  count : Std.Usize
  openings : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  listed : alloc.vec.Vec Std.U8
  start : Std.Usize
  places : Std.Usize

/-- [moulin_mpc::prep::Prep]
    Source: 'moulin/mpc/src/prep.rs' -/
structure prep.Prep (E : Type) where
  program : moulin_mpc.program.Program
  tosses : toss.Tosses
  next_seed : Array Std.U8 64#usize
  layout : moulin_mpc.layout.Layout
  engine : Option E
  products : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  first : Option channel.Landed

/-- Trait declaration: [moulin_mpc::program::outside::Linear]
    Source: 'moulin/mpc/src/program/outside.rs' -/
structure program.outside.Linear (Self : Type) where
  apply : Self → Slice moulin_core.field.Fp → Result (moulin_core.secret.Secret
    (alloc.vec.Vec moulin_core.field.Fp))
  transpose : Self → Slice moulin_core.field.Fp → Result (alloc.vec.Vec
    moulin_core.field.Fp)
  reads : Self → Std.Usize → Result (Option (alloc.vec.Vec Std.Usize))

/-- [moulin_mpc::session::Next]
    Source: 'moulin/mpc/src/session.rs' -/
inductive session.Next where
| Round : channel.Round → session.Next
| Store :
  moulin_core.secret.Secret (alloc.vec.Vec Std.U8) →
  channel.Round →
  session.Next
| Last : channel.Round → session.Next
| Done : session.Next
def _root_.moulin_mpc.session.Next.read_discriminant (x : session.Next) : Std.Isize :=
  match x with
  | session.Next.Round .. => 0#isize
  | session.Next.Store .. => 1#isize
  | session.Next.Last .. => 2#isize
  | session.Next.Done .. => 3#isize
instance session.Next.discriminant : Discriminant (session.Next) Std.Isize := ⟨session.Next.read_discriminant⟩

/-- Trait declaration: [moulin_mpc::session::Session]
    Source: 'moulin/mpc/src/session.rs' -/
structure session.Session (Self : Type) (Self_Context : Type) (Self_AtParty :
  Type) (Self_AtCoordinator : Type) where
  channel : Self → Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel → Self))
  served : Self → Self_Context → Result Bool
  step : Self → Self_Context → moulin_mpc.channel.Landed → Result ((core.result.Result
    session.Next error.Abort) × Self)
  hand_out : Self → Slice Std.U64 → Result (alloc.vec.Vec (alloc.vec.Vec
    moulin_core.field.Fp))
  party_result : Self → Result ((core.result.Result Self_AtParty error.Abort) ×
    Self)
  coordinator_result : Self → Result ((core.result.Result Self_AtCoordinator
    error.Abort) × Self)

/-- [moulin_mpc::session::Step]
    Source: 'moulin/mpc/src/session.rs' -/
inductive session.Step (T : Type) where
| Send : alloc.vec.Vec Std.U8 → session.Step T
| Listen : session.Step T
| Store :
  moulin_core.secret.Secret (alloc.vec.Vec Std.U8) →
  alloc.vec.Vec Std.U8 →
  session.Step T
| Last : alloc.vec.Vec Std.U8 → session.Step T
| Done : T → session.Step T
def _root_.moulin_mpc.session.Step.read_discriminant {T : Type} (x : session.Step T) : Std.Isize :=
  match x with
  | session.Step.Send .. => 0#isize
  | session.Step.Listen .. => 1#isize
  | session.Step.Store .. => 2#isize
  | session.Step.Last .. => 3#isize
  | session.Step.Done .. => 4#isize
instance session.Step.discriminant {T : Type} : Discriminant (session.Step T) Std.Isize := ⟨session.Step.read_discriminant⟩

/-- [moulin_mpc::session::Party]
    Source: 'moulin/mpc/src/session.rs' -/
structure session.Party (S : Type) where
  session : Option S

/-- [moulin_mpc::session::Replies]
    Source: 'moulin/mpc/src/session.rs' -/
structure session.Replies where
  common : alloc.vec.Vec Std.U8
  thin : alloc.vec.Vec Std.U8
  «private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  new : Std.Usize

/-- [moulin_mpc::session::Turn]
    Source: 'moulin/mpc/src/session.rs' -/
structure session.Turn (T : Type) where
  readers : alloc.vec.Vec Std.Usize
  replies : session.Replies
  done : Option T

/-- [moulin_mpc::session::Coordinator]
    Source: 'moulin/mpc/src/session.rs' -/
structure session.Coordinator (S : Type) where
  session : S
  gather : Option moulin_mpc.gather.Gather
  last : Bool

end moulin_mpc
