-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.GlazeProof.Funs
import Rust.Glaze.Funs
import Rust.MoulinUnaided.Funs
import Rust.GlazeDealer.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

/-- [glaze_proof::hash::Tree]
    Source: 'glaze/proof/src/hash.rs' -/
structure glaze_proof.hash.Tree where
  levels : alloc.vec.Vec (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [glaze_proof::pcs::Nodes]
    Source: 'glaze/proof/src/pcs.rs' -/
@[discriminant isize]
inductive glaze_proof.pcs.Nodes where
| Whole : glaze_proof.hash.Tree → glaze_proof.pcs.Nodes
| Cap : alloc.vec.Vec (Array Std.U8 64#usize) → glaze_proof.pcs.Nodes

/-- [glaze_proof::pcs::Batch]
    Source: 'glaze/proof/src/pcs.rs' -/
structure glaze_proof.pcs.Batch where
  matrix : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)
  extra : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)
  polys : alloc.vec.Vec (alloc.vec.Vec glaze_proof.field.Fp)
  table : alloc.vec.Vec glaze_proof.field.Fp
  salts : alloc.vec.Vec Std.U8
  tree : glaze_proof.pcs.Nodes
  root : Array Std.U8 64#usize
  test : alloc.vec.Vec glaze_proof.field.Fp

/-- [glaze_joined::form::Params]
    Source: 'glaze/joined/src/form.rs' -/
structure form.Params where
  digest : Std.Usize
  width : Std.Usize
  rows : Std.Usize
  layers : Std.Usize
  points : Std.Usize
  combinations : Std.Usize
  log_leaves : Std.U32
  positions : Std.Usize
  tests : Std.Usize
  work : Array Std.U32 2#usize

/-- [glaze_joined::argument::Setup]
    Source: 'glaze/joined/src/argument.rs' -/
structure argument.Setup where
  p : form.Params
  pairs : alloc.vec.Vec (Std.Usize × Std.Usize)
  shape : glaze_proof.pcs.Shape
  row : glaze_proof.poly.Interp
  places : glaze_proof.poly.Interp

/-- [glaze_joined::argument::Writer]
    Source: 'glaze/joined/src/argument.rs' -/
structure argument.Writer where
  out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  acc : Std.U128
  held : Std.U32

/-- [glaze_joined::argument::Committed]
    Source: 'glaze/joined/src/argument.rs' -/
structure argument.Committed where
  polys : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    glaze_proof.field.Fp))
  batch : glaze_proof.pcs.Batch

/-- [glaze_joined::tree::Sponges]
    Source: 'glaze/joined/src/tree.rs' -/
structure tree.Sponges where
  state : zeroize.Zeroizing (Array Std.U64 100#usize)
  between : zeroize.Zeroizing (Array Std.U64 100#usize)
  words : Std.Usize

/-- [glaze_joined::tree::Room]
    Source: 'glaze/joined/src/tree.rs' -/
structure tree.Room where
  four : tree.Sponges
  x : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)
  words : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  level : Array Std.U64 512#usize
  up : Array Std.U64 512#usize
  leaf : Array Std.U64 25#usize
  node : Array Std.U64 25#usize
  powers : alloc.vec.Vec glaze_proof.field.Fp

/-- [glaze_joined::argument::Sum]
    Source: 'glaze/joined/src/argument.rs' -/
structure argument.Sum where
  lin : alloc.vec.Vec glaze_proof.field.Fp
  quad : alloc.vec.Vec glaze_proof.field.Fp
  target : glaze_proof.field.Fp

/-- [glaze_joined::argument::Claimed]
    Source: 'glaze/joined/src/argument.rs' -/
structure argument.Claimed where
  points : alloc.vec.Vec glaze_proof.field.Fp
  v : alloc.vec.Vec glaze_proof.field.Fp
  masked : alloc.vec.Vec glaze_proof.field.Fp

/-- [glaze_joined::form::Form]
    Source: 'glaze/joined/src/form.rs' -/
structure form.Form where
  kind : Std.U8
  level : Std.U8

/-- [glaze_joined::form::Test]
    Source: 'glaze/joined/src/form.rs' -/
structure form.Test where
  rows : Std.Usize
  sigma : Std.I64
  bound : Std.I64
  z_bits : Std.U32
  per_square : Std.I128
  log_m : Std.I128

/-- [glaze_joined::form::Layout]
    Source: 'glaze/joined/src/form.rs' -/
structure form.Layout where
  block : form.Params
  key : form.Params
  test : form.Test

/-- [glaze_joined::relation::Block]
    Source: 'glaze/joined/src/relation.rs' -/
structure relation.Block where
  layout : form.Layout
  context : Array Std.U8 70#usize
  seed : Array Std.U8 32#usize
  kappa : Array Std.I32 128#usize
  nu : Array glaze_proof.field.Fp 4#usize

/-- [glaze_joined::relation::Fail]
    Source: 'glaze/joined/src/relation.rs' -/
@[discriminant isize]
inductive relation.Fail where
| Witness : relation.Fail
| Tries : relation.Fail
| Form : relation.Fail

/-- [glaze_joined::steer::Table]
    Source: 'glaze/joined/src/steer.rs' -/
structure steer.Table where
  format : glaze.params.Format
  signers : Std.Usize
  cell : Std.I64
  centrings : Std.Usize
  moves : Std.Usize
  file : glaze.centred.File
  first : alloc.vec.Vec (Array Std.U32 256#usize)
  second : alloc.vec.Vec (Array Std.U32 512#usize)
  moved : alloc.vec.Vec (Array Std.U32 768#usize)
  coarse : alloc.vec.Vec (Array Std.U16 768#usize)
  t0 : alloc.vec.Vec (Array Std.I16 768#usize)
  reach : (Std.U16 × Std.I16)

/-- [glaze_joined::relation::Numbers]
    Source: 'glaze/joined/src/relation.rs' -/
structure relation.Numbers where
  m0 : Std.I64
  m1 : Std.I64
  b : Std.I64
  constant : Std.I64
  slack : Std.I64
  n1 : Std.I64
  layout : form.Layout

/-- [glaze_joined::rows::Follows]
    Source: 'glaze/joined/src/rows.rs' -/
structure rows.Follows where
  score : glaze.params.Derived
  check : glaze.params.Derived
  numbers : relation.Numbers
  half_t : Std.I128
  lift : Std.I128
  root : Std.I128
  far : Std.U64

/-- [glaze_joined::rows::Row]
    Source: 'glaze/joined/src/rows.rs' -/
structure rows.Row where
  core : glaze.params.Row
  b5 : Std.I64
  m1 : Std.I64
  slack : Std.I64
  comb : Std.Usize
  d0 : Std.I64
  centrings : Std.U32
  moves : Std.U32
  groups : Array Std.I64 2#usize
  form : glaze_joined.form.Form

/-- [glaze_joined::keys::GroupParts]
    Source: 'glaze/joined/src/keys.rs' -/
structure keys.GroupParts where
  row : rows.Row
  follows : rows.Follows
  «public» : glaze.fips.Public
  digest : Array Std.U8 64#usize
  steering : steer.Table
  «name» : Array Std.U8 65#usize
  samplers : glaze.nonce.Samplers
  centre : Option (alloc.vec.Vec (Array Std.I64 256#usize))

/-- [glaze_joined::keys::Group]
    Source: 'glaze/joined/src/keys.rs' -/
@[reducible]
def _root_.glaze_joined.keys.Group := keys.GroupParts

/-- [glaze_joined::keys::KeyParts]
    Source: 'glaze/joined/src/keys.rs' -/
structure keys.KeyParts where
  id : Std.Usize
  share : alloc.vec.Vec (Array Std.I64 256#usize)
  scale : Std.I64
  tested : glaze.key.Tested
  row : Std.U8
  form : glaze_joined.form.Form
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)
  set : alloc.vec.Vec Std.Usize
  group : Array Std.U8 64#usize

/-- [glaze_joined::keys::Key]
    Source: 'glaze/joined/src/keys.rs' -/
@[reducible]
def _root_.glaze_joined.keys.Key := keys.KeyParts

/-- [glaze_joined::late::Radii]
    Source: 'glaze/joined/src/late.rs' -/
structure late.Radii where
  salts : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))
  leaves : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))

/-- [glaze_joined::listing::Shares]
    Source: 'glaze/joined/src/listing.rs' -/
structure listing.Shares where
  e : alloc.vec.Vec glaze_proof.field.Fp
  mu : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)

/-- [glaze_joined::pool::Ready]
    Source: 'glaze/joined/src/pool.rs' -/
structure pool.Ready where
  sid : Array Std.U8 64#usize
  last : Array Std.U8 64#usize
  toss : Array Std.U8 64#usize
  set : alloc.vec.Vec Std.Usize
  party : Std.Usize
  group : Array Std.U8 64#usize
  «name» : Array Std.U8 65#usize
  blocks : Std.Usize
  per_block : Std.Usize
  e : alloc.vec.Vec glaze_proof.field.Fp
  mu : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)
  own_links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)
  links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)
  nodes : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  ties : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)
  caps : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  leaves : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  nu : Array glaze_proof.field.Fp 4#usize
  early : Array Std.U8 64#usize
  roots : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  halves : alloc.vec.Vec Std.U8

/-- [glaze_joined::relation::tossed::Fixed]
    Source: 'glaze/joined/src/relation/tossed.rs' -/
structure relation.tossed.Fixed where
  committed : argument.Committed
  context : Array Std.U8 70#usize
  first : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  string : Array Std.U8 64#usize

/-- [glaze_joined::relation::Pre]
    Source: 'glaze/joined/src/relation.rs' -/
structure relation.Pre where
  a : Array Std.I32 257#usize
  j : Array Std.U8 2#usize
  e : Array glaze_proof.field.Fp 4#usize
  mu : Array glaze_proof.field.Fp 4#usize

/-- [glaze_joined::relation::Statement]
    Source: 'glaze/joined/src/relation.rs' -/
structure relation.Statement where
  context : Array Std.U8 70#usize
  binding : Array Std.U8 64#usize
  attempt : Std.U64
  numbers : relation.Numbers
  c : Array Std.I64 256#usize
  rotation : alloc.vec.Vec Std.I16
  shifts : Array Std.U8 2#usize
  lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize
  upsilon : Array (Array glaze_proof.field.Fp 128#usize) 4#usize
  tie : Array glaze_proof.field.Fp 4#usize
  score : glaze_proof.field.Fp
  link : Array glaze_proof.field.Fp 4#usize

/-- [glaze_joined::relation::Opened]
    Source: 'glaze/joined/src/relation.rs' -/
structure relation.Opened where
  block : Array Std.U8 64#usize
  leaf : Array Std.U8 64#usize

/-- [glaze_joined::relation::Sent]
    Source: 'glaze/joined/src/relation.rs' -/
structure relation.Sent where
  root : Array Std.U8 64#usize
  test : alloc.vec.Vec glaze_proof.field.Fp
  block : Array Std.U8 64#usize
  leaf : alloc.vec.Vec glaze_proof.field.Fp
  salt : Array Std.U8 32#usize
  masked : alloc.vec.Vec glaze_proof.field.Fp
  z : alloc.vec.Vec Std.I64
  later : alloc.vec.Vec glaze_proof.field.Fp
  flips : alloc.vec.Vec Std.U8

/-- [glaze_joined::relation::Trial]
    Source: 'glaze/joined/src/relation.rs' -/
structure relation.Trial where
  g : alloc.vec.Vec Std.I16
  masked : alloc.vec.Vec glaze_proof.field.Fp
  z : alloc.vec.Vec Std.I64

/-- [glaze_joined::sign::Called]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Called where
  y : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))
  content : Array Std.U8 64#usize
  attempt : Std.Usize
  c_tilde : Array Std.U8 64#usize
  scores : alloc.vec.Vec glaze_proof.field.Fp
  seeds : alloc.vec.Vec Std.U8

/-- [glaze_joined::sign::tossed::Held]
    Source: 'glaze/joined/src/sign/tossed.rs' -/
structure sign.tossed.Held where
  called : sign.Called
  part : relation.tossed.Fixed
  secret : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  path : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [glaze_joined::sign::tossed::View]
    Source: 'glaze/joined/src/sign/tossed.rs' -/
structure sign.tossed.View where
  digest : Array Std.U8 64#usize
  links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)
  strings : alloc.vec.Vec Std.U8

/-- [glaze_joined::sign::tossed::Stage]
    Source: 'glaze/joined/src/sign/tossed.rs' -/
@[discriminant isize]
inductive sign.tossed.Stage where
| Fixed : sign.tossed.Held → sign.tossed.Stage
| Called : sign.tossed.Held → sign.tossed.View → sign.tossed.Stage
| Opened :
  sign.Called →
  sign.tossed.View →
  alloc.vec.Vec Std.U8 →
  alloc.vec.Vec (Array Std.Usize 10#usize) →
  sign.tossed.Stage

/-- [glaze_joined::sign::Scored]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Scored where
  c_tilde : alloc.vec.Vec (Array Std.U8 64#usize)
  live : alloc.vec.Vec Bool
  scores : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)

/-- [glaze_joined::sign::Bound]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Bound where
  digest : Array Std.U8 64#usize
  content : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize

/-- [glaze_joined::sign::Drawn]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Drawn where
  y : alloc.vec.Vec (Array Std.I64 256#usize)
  latent : glaze.latent.Latent
  radius : Std.I64
  fixed : glaze.latent.Fixed

/-- [glaze_joined::sign::Committed]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Committed where
  drawn : alloc.vec.Vec sign.Drawn
  seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  radii : late.Radii

/-- [glaze_joined::sign::Block]
    Source: 'glaze/joined/src/sign.rs' -/
@[discriminant isize]
inductive sign.Block where
| Fresh : sign.Block
| Committed : sign.Committed → sign.Block
| Bound : sign.Committed → sign.Bound → sign.Block
| Scored : sign.Committed → sign.Bound → sign.Scored → sign.Block
| Proved : sign.Called → sign.Block
| Tossed : sign.tossed.Stage → sign.Block
| Spent : sign.Block

/-- [glaze_joined::sign::Pool]
    Source: 'glaze/joined/src/sign.rs' -/
structure sign.Pool where
  ready : pool.Ready
  place : Std.Usize
  state : alloc.vec.Vec sign.Block

/-- [glaze_joined::sign::Abort]
    Source: 'glaze/joined/src/sign.rs' -/
@[discriminant isize]
inductive sign.Abort where
| Malformed : sign.Abort
| Coordinator : sign.Abort
| Proof : sign.Abort
| Nobody : sign.Abort
| Key : sign.Abort
| Bytes : sign.Abort
| Gates : sign.Abort

/-- [glaze_joined::slots::Shape]
    Source: 'glaze/joined/src/slots.rs' -/
structure slots.Shape where
  cross : Array Std.Usize 3#usize
  tree : Std.Usize
  groups : Array Std.Usize 3#usize

/-- [glaze_joined::slots::Slots]
    Source: 'glaze/joined/src/slots.rs' -/
structure slots.Slots where
  coins : Std.Usize
  chain : Std.Usize
  index : Std.Usize
  shape : slots.Shape
  places : alloc.vec.Vec Std.U32
  width : Std.Usize
  layout : moulin_mpc.layout.Layout

/-- [glaze_joined::squares::Target]
    Source: 'glaze/joined/src/squares.rs' -/
@[discriminant isize]
inductive squares.Target where
| Chain : Std.Usize → squares.Target
| Low : Std.Usize → squares.Target
| High : Std.Usize → squares.Target
| Term : squares.Target

/-- [glaze_joined::squares::Asked]
    Source: 'glaze/joined/src/squares.rs' -/
structure squares.Asked where
  masked : moulin_mpc.program.Wires
  mask : moulin_mpc.program.Wires
  squares : Array moulin_mpc.program.Wires 2#usize
  target : glaze_joined.squares.Target

/-- [glaze_joined::squares::Squares]
    Source: 'glaze/joined/src/squares.rs' -/
structure squares.Squares where
  slots : glaze_joined.slots.Slots
  far : Std.U64
  stage : Std.Usize
  used : Std.Usize
  asked : alloc.vec.Vec squares.Asked
  chain : alloc.vec.Vec moulin_mpc.program.Wires
  low : Array moulin_mpc.program.Wires 8#usize
  high : Array moulin_mpc.program.Wires 16#usize
  terms : alloc.vec.Vec moulin_mpc.program.Wires
  e : moulin_mpc.program.Wires

end glaze_joined
