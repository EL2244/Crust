-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.GlazeProof.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

/-- [glaze::centred::File]
    Source: 'glaze/core/src/centred.rs' -/
structure centred.File where
  dual : alloc.vec.Vec (Array Std.U8 256#usize)
  mu : alloc.vec.Vec (Array Std.I16 512#usize)
  y : alloc.vec.Vec (Array Std.I32 256#usize)
  v0 : Array Std.I32 256#usize

/-- [glaze::draw::Draw]
    Source: 'glaze/core/src/draw.rs' -/
@[reducible]
def _root_.glaze.draw.Draw := mldsa.keccak.Stream

/-- [glaze::steer::Pick]
    Source: 'glaze/core/src/steer.rs' -/
structure steer.Pick where
  offset : (Std.Usize × Std.Usize)
  first : Option (Array Std.I64 256#usize)
  w1 : alloc.vec.Vec (Array Std.U32 256#usize)
  c_tilde : Array Std.U8 64#usize
  c : Array Std.I64 256#usize

/-- [glaze::params::Format]
    Source: 'glaze/core/src/params.rs' -/
@[discriminant isize]
inductive params.Format where
| MlDsa65 : params.Format
| MlDsa87 : params.Format

/-- [glaze::steer::Table]
    Source: 'glaze/core/src/steer.rs' -/
structure steer.Table where
  format : params.Format
  cell : Std.I64
  coarse_pos : alloc.vec.Vec (Array Std.U8 768#usize)
  coarse_neg : alloc.vec.Vec (Array Std.U8 768#usize)
  second : alloc.vec.Vec (Array Std.U16 768#usize)
  cols : Array (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize
  t0 : alloc.vec.Vec (Array Std.I64 256#usize)
  reach : (Std.I64 × Std.I64)
  centred : Option (glaze.centred.File × (alloc.vec.Vec (Array Std.U32 256#usize)))

/-- [glaze::params::Row]
    Source: 'glaze/core/src/params.rs' -/
structure params.Row where
  format : params.Format
  t : Std.Usize
  n : Std.Usize
  signers : Std.Usize
  widths : Array Std.I64 2#usize
  dev1 : Std.I64
  dev2 : Std.I64
  b : Std.I64
  level : Std.I64
  chain : Std.Usize
  cell_bits : Std.U32
  per_block : Std.Usize
  number : Std.U8
  dev0 : Std.I64
  bar : Std.I64

/-- [glaze::params::Derived]
    Source: 'glaze/core/src/params.rs' -/
structure params.Derived where
  format : params.Format
  cell : Std.I64
  cell_bits : Std.U32
  m0 : Std.I64
  scale : Std.I128
  inverse_scale : Std.I128
  b : Std.I64
  half_b2 : Std.I128
  half_b2_units : Std.I64
  level : Std.I64
  window : Std.I64
  slack : Std.I64
  var1 : (Std.I64 × Std.I64)
  var2 : (Std.I64 × Std.I64)
  var0 : (Std.I64 × Std.I64)

/-- [glaze::centred::Passed]
    Source: 'glaze/core/src/centred.rs' -/
structure centred.Passed where
  row : Std.U8
  bd : Array Std.U8 64#usize
  pd : Array Std.U8 64#usize

/-- [glaze::centred::Installed]
    Source: 'glaze/core/src/centred.rs' -/
structure centred.Installed where
  row : Std.U8
  tr : Array Std.U8 64#usize
  table : steer.Table
  «name» : Array Std.U8 65#usize
  passed : centred.Passed

/-- [glaze::centred::Refused]
    Source: 'glaze/core/src/centred.rs' -/
@[discriminant isize]
inductive centred.Refused where
| Length : centred.Refused
| Row : centred.Refused
| Rate : centred.Refused

/-- [glaze::fips::Public]
    Source: 'glaze/core/src/fips.rs' -/
structure fips.Public where
  format : params.Format
  rho : Array Std.U8 32#usize
  a : mldsa.ring.Matrix
  t1 : alloc.vec.Vec (Array Std.U32 256#usize)
  t0 : alloc.vec.Vec (Array Std.I64 256#usize)
  pk : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize

/-- [glaze::list::List]
    Source: 'glaze/core/src/list.rs' -/
structure list.List where
  rows : alloc.vec.Vec Std.U8
  sets : alloc.vec.Vec Std.U32

/-- [glaze::key::Rest]
    Source: 'glaze/core/src/key.rs' -/
structure key.Rest where
  x : alloc.vec.Vec (Array Std.I64 256#usize)
  scale : Std.I64

/-- [glaze::check::Steps]
    Source: 'glaze/core/src/check.rs' -/
structure check.Steps where
  upper : Array Std.I128 3#usize
  target : Array Std.I128 128#usize

/-- [glaze::key::KeyCheck]
    Source: 'glaze/core/src/key.rs' -/
@[discriminant isize]
inductive key.KeyCheck where
| Length : key.KeyCheck
| Range : key.KeyCheck
| Pad : key.KeyCheck
| Upper : key.KeyCheck
| Cover : key.KeyCheck

/-- [glaze::key::Tested]
    Source: 'glaze/core/src/key.rs' -/
structure key.Tested where
  rest : key.Rest
  kappa : Array Std.I64 256#usize
  inverse : Array Std.I128 256#usize
  phi : Array Std.I128 256#usize
  variances : Array (Std.I64 × Std.I64) 2#usize
  wide : (Std.I64 × Std.I64)
  row : Std.U8
  bound : (Std.I64 × Std.I64)
  l : Std.Usize

/-- [glaze::latent::Fixed]
    Source: 'glaze/core/src/latent.rs' -/
structure latent.Fixed where
  direction : alloc.vec.Vec Std.I128
  a : alloc.vec.Vec Std.I64
  j : Std.Usize
  j2 : Std.Usize

/-- [glaze::latent::Toss]
    Source: 'glaze/core/src/latent.rs' -/
structure latent.Toss where
  shift : Std.Usize
  shift2 : Std.Usize

/-- [glaze::latent::Latent]
    Source: 'glaze/core/src/latent.rs' -/
structure latent.Latent where
  shell : Std.Usize
  rho : Std.I128
  g : alloc.vec.Vec Std.I128

/-- [glaze::rotation::Rotation]
    Source: 'glaze/core/src/rotation.rs' -/
structure rotation.Rotation where
  vectors : alloc.vec.Vec (alloc.vec.Vec Std.I64)
  squares : alloc.vec.Vec Std.I128
  signs : alloc.vec.Vec Std.I8
  «name» : alloc.vec.Vec Std.U8

/-- [glaze::session::Coin]
    Source: 'glaze/core/src/session.rs' -/
structure session.Coin where
  e : glaze_proof.field.Fp
  mu : Array glaze_proof.field.Fp 4#usize
  key : Array glaze_proof.field.Fp 3#usize
  macs : Array (Array glaze_proof.field.Fp 3#usize) 5#usize

/-- [glaze::list::Entry]
    Source: 'glaze/core/src/list.rs' -/
structure list.Entry where
  version : Std.U8
  id : Std.Usize
  row : Std.U8
  set : alloc.vec.Vec Std.Usize
  share : alloc.vec.Vec (Array Std.I64 256#usize)
  rest : alloc.vec.Vec (Array Std.I64 256#usize)
  scale : Std.I64
  kappa : Array Std.I32 128#usize
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  digest : Array Std.U8 64#usize

/-- [glaze::list::Load]
    Source: 'glaze/core/src/list.rs' -/
@[discriminant isize]
inductive list.Load where
| Unlisted : list.Load
| Damaged : list.Load
| Faulty : list.Load

/-- [glaze::session::Key]
    Source: 'glaze/core/src/session.rs' -/
structure session.Key where
  id : Std.Usize
  share : alloc.vec.Vec (Array Std.I64 256#usize)
  scale : Std.I64
  tested : key.Tested
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  set : alloc.vec.Vec Std.Usize
  group : Array Std.U8 64#usize
  list : Option glaze.list.List

/-- [glaze::normal::Rounder]
    Source: 'glaze/core/src/normal.rs' -/
structure normal.Rounder where
  sums : alloc.vec.Vec Std.U128

/-- [glaze::nonce::Samplers]
    Source: 'glaze/core/src/nonce.rs' -/
structure nonce.Samplers where
  shape : gauss.Shape
  wide : Option gauss.Planes
  rounder : normal.Rounder
  l : Std.Usize
  k : Std.Usize
  cell : Std.I64

/-- [glaze::nonce::Nonce]
    Source: 'glaze/core/src/nonce.rs' -/
structure nonce.Nonce where
  y : alloc.vec.Vec (Array Std.I64 256#usize)
  cells : alloc.vec.Vec (Array Std.U16 256#usize)

/-- [glaze::session::Abort]
    Source: 'glaze/core/src/session.rs' -/
@[discriminant isize]
inductive session.Abort where
| Malformed : session.Abort
| Coordinator : session.Abort
| Party : Std.Usize → session.Abort
| Nobody : session.Abort
| Key : session.Abort

/-- [glaze::session::Group]
    Source: 'glaze/core/src/session.rs' -/
structure session.Group where
  row : params.Row
  derived : params.Derived
  «public» : fips.Public
  steering : steer.Table
  samplers : nonce.Samplers
  proof : glaze_proof.params.Params
  per_block : Std.Usize
  centre : Option (alloc.vec.Vec (Array Std.I64 256#usize))
  «name» : Option (Array Std.U8 65#usize)

/-- [glaze::session::Coins]
    Source: 'glaze/core/src/session.rs' -/
structure session.Coins where
  pool : Array Std.U8 32#usize
  set : alloc.vec.Vec Std.Usize
  party : Std.Usize
  group : Array Std.U8 64#usize
  chain : Std.Usize
  far : Std.U64
  «name» : Option (Array Std.U8 65#usize)
  shares : alloc.vec.Vec session.Coin

/-- [glaze::session::Reader]
    Source: 'glaze/core/src/session.rs' -/
structure session.Reader where
  b : Slice Std.U8
  «at» : Std.Usize

/-- [glaze::session::Drawn]
    Source: 'glaze/core/src/session.rs' -/
structure session.Drawn where
  latent : glaze.latent.Latent
  nonce : glaze.nonce.Nonce

/-- [glaze::session::Bound]
    Source: 'glaze/core/src/session.rs' -/
structure session.Bound where
  content : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  sums : alloc.vec.Vec Std.U8
  cms : alloc.vec.Vec (Array Std.U8 64#usize)
  picks : alloc.vec.Vec (Option steer.Pick)
  scores : alloc.vec.Vec glaze_proof.field.Fp

/-- [glaze::session::Block]
    Source: 'glaze/core/src/session.rs' -/
@[discriminant isize]
inductive session.Block where
| Fresh : session.Block
| Committed :
  alloc.vec.Vec session.Drawn →
  zeroize.Zeroizing (Array Std.U8 32#usize) →
  Array Std.U8 64#usize →
  session.Block
| Bound : alloc.vec.Vec session.Drawn → session.Bound → session.Block
| Proved :
  zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)) →
  Array glaze_proof.field.Fp 4#usize →
  session.Bound →
  Std.Usize →
  alloc.vec.Vec glaze_proof.field.Fp →
  session.Block
| Used : session.Block

/-- [glaze::tree::Tree]
    Source: 'glaze/core/src/tree.rs' -/
structure tree.Tree where
  levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [glaze::session::Link]
    Source: 'glaze/core/src/session.rs' -/
@[discriminant isize]
inductive session.Link where
| Started : session.Link
| Echoed : session.Link
| Tossed :
  Array Std.U8 64#usize →
  Array glaze_proof.field.Fp 4#usize →
  alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize) →
  session.Link
| Opened :
  Array Std.U8 64#usize →
  Array glaze_proof.field.Fp 4#usize →
  alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize) →
  session.Link
| Committed :
  Array Std.U8 64#usize →
  Array glaze_proof.field.Fp 4#usize →
  alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize) →
  Array glaze_proof.field.Fp 3#usize →
  Array Std.U8 32#usize →
  Array Std.U8 64#usize →
  session.Link
| Settling :
  Array Std.U8 64#usize →
  Array glaze_proof.field.Fp 4#usize →
  alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize) →
  alloc.vec.Vec (Array Std.U8 64#usize) →
  session.Link
| Ready : session.Link

/-- [glaze::session::Checked]
    Source: 'glaze/core/src/session.rs' -/
structure session.Checked where
  seed : Array Std.U8 64#usize
  lambda : Array glaze_proof.field.Fp 4#usize
  links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)

/-- [glaze::session::Pool]
    Source: 'glaze/core/src/session.rs' -/
structure session.Pool where
  id : Array Std.U8 32#usize
  set : alloc.vec.Vec Std.Usize
  place : Std.Usize
  blocks : Std.Usize
  coins : alloc.vec.Vec session.Coin
  fixed : alloc.vec.Vec latent.Fixed
  block_seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))
  block_digests : alloc.vec.Vec (Array Std.U8 64#usize)
  salts : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  tree : glaze.tree.Tree
  toss_secret : Array Std.U8 32#usize
  toss_commit : Array Std.U8 64#usize
  check_secret : Array Std.U8 32#usize
  check_commit : Array Std.U8 64#usize
  roots : alloc.vec.Vec (Array Std.U8 64#usize)
  toss_commits : alloc.vec.Vec (Array Std.U8 64#usize)
  check_commits : alloc.vec.Vec (Array Std.U8 64#usize)
  link : session.Link
  toss : Option session.Checked
  state : alloc.vec.Vec session.Block

/-- [glaze::session::Signer]
    Source: 'glaze/core/src/session.rs' -/
structure session.Signer where
  group : alloc.sync.Arc session.Group
  key : session.Key
  coins : Option session.Coins
  pool : Option session.Pool
  last_pool : Option (Array Std.U8 32#usize)

/-- [glaze::session::Public]
    Source: 'glaze/core/src/session.rs' -/
structure session.Public where
  party : Array Std.U8 2#usize
  attempt : Std.U64
  challenge : Array Std.I8 256#usize
  rotation : alloc.vec.Vec Std.I16
  shifts : Array Std.U8 2#usize
  link : Array glaze_proof.field.Fp 4#usize
  context : alloc.vec.Vec Std.U8

/-- [glaze::session::Claimed]
    Source: 'glaze/core/src/session.rs' -/
structure session.Claimed where
  content : Array Std.U8 64#usize
  sent : glaze_proof.field.Fp
  links : Array glaze_proof.field.Fp 4#usize
  block : Array Std.U8 64#usize
  opened : Slice glaze_proof.field.Fp

/-- [glaze::session::Proved]
    Source: 'glaze/core/src/session.rs' -/
structure session.Proved where
  links : Array glaze_proof.field.Fp 4#usize
  opened : alloc.vec.Vec glaze_proof.field.Fp
  salt : Slice Std.U8
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  block : Array Std.U8 64#usize
  block_path : alloc.vec.Vec (Array Std.U8 64#usize)
  proof : Slice Std.U8

end glaze
