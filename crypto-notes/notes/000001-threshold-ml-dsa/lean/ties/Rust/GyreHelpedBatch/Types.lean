-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GyreHelped.Funs
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::check::Log]
    Source: 'gyre-helped/src/check.rs' -/
structure check.Log where
  xs : alloc.vec.Vec Std.U32
  ys : alloc.vec.Vec Std.U32
  starts : alloc.vec.Vec Std.Usize
  lin : alloc.vec.Vec Std.U32
  res : alloc.vec.Vec Std.U32

/-- [gyre_helped::shows::Kind]
    Source: 'gyre-helped/src/shows.rs' -/
@[discriminant isize]
inductive shows.Kind where
| Open : shows.Kind
| Keep : shows.Kind

/-- [gyre_helped::shows::Show]
    Source: 'gyre-helped/src/shows.rs' -/
structure shows.Show where
  pairs : alloc.vec.Vec (Std.U32 × Std.U32)
  lin : Std.U32
  kind : shows.Kind

/-- Trait declaration: [gyre_helped::check::Entry]
    Source: 'gyre-helped/src/check.rs' -/
structure check.Entry (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeZeroizeInst : zeroize.Zeroize Self
  zero : Result Self
  plus : Self → Self → Result Self
  scaled : Self → Std.U32 → Result Self
  times : Self → extension.Ext 16#usize → Result (extension.Ext 16#usize)
  wide : Self → Result (extension.Ext 16#usize)

/-- [gyre_helped::check::Fold]
    Source: 'gyre-helped/src/check.rs' -/
structure check.Fold where
  chunks : Std.Usize
  n : Std.Usize
  masked : Bool
  base : alloc.vec.Vec Std.U32
  extra : alloc.vec.Vec Std.U32
  ext : alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- [gyre_helped::check::Column]
    Source: 'gyre-helped/src/check.rs' -/
@[reducible]
def _root_.gyre_helped.check.Column (T : Type) := alloc.vec.Vec T

/-- [gyre_helped::check::Walk]
    Source: 'gyre-helped/src/check.rs' -/
structure check.Walk where
  «show» : Std.Usize
  power : extension.Ext 16#usize
  gamma : extension.Ext 16#usize

/-- [gyre_helped::circuit::Dest]
    Source: 'gyre-helped/src/circuit.rs' -/
@[discriminant isize]
inductive circuit.Dest where
| Square : Std.Usize → circuit.Dest
| TritSquare : Std.Usize → circuit.Dest
| Cube : Std.Usize → circuit.Dest
| TestSquare : Std.Usize → circuit.Dest
| TestA : Std.Usize → circuit.Dest
| Sum : Std.Usize → circuit.Dest
| Times : Std.Usize → circuit.Dest
| Range : Std.Usize → circuit.Dest
| Xi : Std.Usize → circuit.Dest
| R : Std.Usize → circuit.Dest
| Short : Std.Usize → circuit.Dest
| D : Std.Usize → circuit.Dest
| Form : Std.Usize → circuit.Dest
| Test : Std.Usize → circuit.Dest
| E : Std.Usize → circuit.Dest

/-- [gyre_helped::shows::View]
    Source: 'gyre-helped/src/shows.rs' -/
structure shows.View where
  row : alloc.vec.Vec Std.U32

/-- [gyre_helped::circuit::Attempts]
    Source: 'gyre-helped/src/circuit.rs' -/
structure circuit.Attempts where
  view : shows.View
  lanes : Std.Usize
  a : mldsa.ring.Matrix
  round : Std.Usize
  dests : alloc.vec.Vec circuit.Dest
  opened : alloc.vec.Vec Std.U32
  bit : alloc.vec.Vec Std.U32
  delta : alloc.vec.Vec Std.U32
  delta_point : alloc.vec.Vec Std.U32
  root : alloc.vec.Vec Std.U32
  trit : alloc.vec.Vec Std.U32
  trit_square : alloc.vec.Vec Std.U32
  over_s : alloc.vec.Vec Std.U32
  over_s2 : alloc.vec.Vec Std.U32
  t : alloc.vec.Vec Std.U32
  sums : alloc.vec.Vec Std.U32
  times : alloc.vec.Vec Std.U32
  test_square : alloc.vec.Vec Std.U32
  test_a : alloc.vec.Vec Std.U32
  form : alloc.vec.Vec Std.U32
  pick_xi : alloc.vec.Vec Std.Usize
  pick_r : alloc.vec.Vec Std.Usize
  same_xi : alloc.vec.Vec Bool
  same_r : alloc.vec.Vec Bool
  xi : alloc.vec.Vec Std.U32
  r : alloc.vec.Vec Std.U32
  short : alloc.vec.Vec Std.U32
  d : alloc.vec.Vec Std.U32
  e : alloc.vec.Vec Std.U32
  void : alloc.vec.Vec Bool
  handed : Bool
  kid : Array Std.U8 64#usize

/-- [gyre_helped::shows::Fresh]
    Source: 'gyre-helped/src/shows.rs' -/
structure shows.Fresh where
  values : alloc.vec.Vec Std.U32
  next : Std.Usize

/-- [gyre_helped::shows::Out]
    Source: 'gyre-helped/src/shows.rs' -/
@[discriminant isize]
inductive shows.Out where
| Kept : Std.U32 → shows.Out
| Opened : alloc.vec.Vec Std.U32 → Std.U32 → shows.Out

/-- Trait declaration: [gyre_helped::shows::Program]
    Source: 'gyre-helped/src/shows.rs' -/
structure shows.Program (Self : Type) where
  fresh : Self → Result Std.Usize
  shows : Self → Result (Array Std.Usize 2#usize)
  ask : Self → gyre_helped.shows.Fresh → Result ((alloc.vec.Vec gyre_helped.shows.Show) × Self ×
    gyre_helped.shows.Fresh)
  take : Self → Slice gyre_helped.shows.Out → Result Self

/-- [gyre_helped::deal::Use]
    Source: 'gyre-helped/src/deal.rs' -/
@[discriminant isize]
inductive deal.Use where
| Random : deal.Use
| Cover : deal.Use
| Pad : deal.Use

/-- [gyre_helped::pack::Geometry]
    Source: 'gyre-helped/src/pack.rs' -/
structure pack.Geometry where
  m : Std.Usize
  h : Std.Usize
  k : Std.Usize
  d : Std.Usize
  to_lanes : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  to_points : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  seeded : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  fill : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  solved : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  cover : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  extract : alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- [gyre_helped::deal::Own]
    Source: 'gyre-helped/src/deal.rs' -/
structure deal.Own where
  randoms : alloc.vec.Vec Std.U32
  covers : alloc.vec.Vec Std.U32

/-- [gyre_helped::engine::Tag]
    Source: 'gyre-helped/src/engine.rs' -/
@[discriminant isize [1,2,3,4]]
inductive engine.Tag where
| Nonce : engine.Tag
| Route : engine.Tag
| Show : engine.Tag
| Open : engine.Tag

/-- [gyre_helped::engine::Step]
    Source: 'gyre-helped/src/engine.rs' -/
@[discriminant isize]
inductive engine.Step where
| Start : engine.Step
| Deal : engine.Step
| First : engine.Step
| Run : engine.Step
| Echo : engine.Step
| Dealt : engine.Step
| Coin : Std.U8 → engine.Step
| Folded : Std.U8 → engine.Step
| FoldEcho : Std.U8 → engine.Step
| Sealed : engine.Step
| Final : engine.Step
| Last : engine.Step
| Passed : engine.Step
| Failed : engine.Step

/-- [gyre_helped::engine::Helper]
    Source: 'gyre-helped/src/engine.rs' -/
structure engine.Helper (P : Type) where
  id : Std.Usize
  m : Std.Usize
  shape : Array Std.Usize 3#usize
  keys : alloc.vec.Vec (Array Std.U8 32#usize)
  kid : Array Std.U8 64#usize
  task : Array Std.U8 32#usize
  nonce : Array Std.U8 64#usize
  step : engine.Step
  program : P
  view : shows.View
  rid : Array Std.U8 64#usize
  dg : Array Std.U8 64#usize
  own : deal.Own
  fresh : shows.Fresh
  randoms : alloc.vec.Vec Std.U32
  covers : alloc.vec.Vec Std.U32
  at_random : Std.Usize
  at_cover : Std.Usize
  pending : alloc.vec.Vec shows.Show
  pending_masks : alloc.vec.Vec Std.U32
  log : check.Log
  plan : alloc.vec.Vec Std.Usize
  u : alloc.vec.Vec (extension.Ext 16#usize)
  v : alloc.vec.Vec (extension.Ext 16#usize)
  z : extension.Ext 16#usize
  chunk : Array (extension.Ext 16#usize) 2#usize
  gamma : extension.Ext 16#usize
  last_coin : extension.Ext 16#usize
  h_masks : alloc.vec.Vec Std.U32
  tested : alloc.vec.Vec Std.U32
  sent : alloc.vec.Vec Std.U32

/-- [gyre_helped::engine::Relay]
    Source: 'gyre-helped/src/engine.rs' -/
@[discriminant isize]
inductive engine.Relay where
| All : alloc.vec.Vec Std.U8 → engine.Relay
| Each : alloc.vec.Vec (alloc.vec.Vec Std.U8) → engine.Relay

/-- [gyre_helped::keycircuit::KeyCircuit]
    Source: 'gyre-helped/src/keycircuit.rs' -/
structure keycircuit.KeyCircuit where
  round : Std.Usize
  tape : alloc.vec.Vec Std.U32
  squares : alloc.vec.Vec Std.U32
  rho : alloc.vec.Vec Std.U32
  s : alloc.vec.Vec Std.U32
  void : Bool

/-- [gyre_helped::keycircuit::Sigmas]
    Source: 'gyre-helped/src/keycircuit.rs' -/
structure keycircuit.Sigmas where
  round : Std.Usize
  k : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))
  sigma : alloc.vec.Vec (extension.Ext 11#usize)
  out : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))

/-- [gyre_helped::keygen::Committee]
    Source: 'gyre-helped/src/keygen.rs' -/
structure keygen.Committee where
  holders : Std.Usize
  threshold : Std.Usize
  helpers : Std.Usize
  corrupt : Std.Usize
  lanes : Std.Usize
  level : Std.Usize
  shared : Bool

/-- [gyre_helped::pack::Tables]
    Source: 'gyre-helped/src/pack.rs' -/
structure pack.Tables where
  seeded : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  fill : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  solved : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  cover : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))

/-- [gyre_helped::keygen::Step]
    Source: 'gyre-helped/src/keygen.rs' -/
@[discriminant u64]
inductive keygen.Step where
| Start : keygen.Step
| Keys : keygen.Step
| Ciphers : keygen.Step
| Deals : keygen.Step
| Circuit : keygen.Step
| Coin : keygen.Step
| CoinEcho : keygen.Step
| Form : keygen.Step
| Rho : keygen.Step
| Vector : keygen.Step
| Products : keygen.Step
| Final : keygen.Step
| Done : keygen.Step
| Failed : keygen.Step

/-- [gyre_helped::links::Linking]
    Source: 'gyre-helped/src/links.rs' -/
structure links.Linking where
  me : Std.Usize
  «name» : Array Std.U8 64#usize
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  own : Array Std.U8 64#usize
  fresh : Array Std.U8 64#usize
  coins : Array Std.U8 32#usize
  sent : alloc.vec.Vec (Array Std.U8 32#usize)
  fresh_keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  fresh_sent : alloc.vec.Vec (Array Std.U8 32#usize)
  lasting : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [gyre_helped::links::Links]
    Source: 'gyre-helped/src/links.rs' -/
structure links.Links where
  lasting : alloc.vec.Vec (Array Std.U8 32#usize)
  run : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [gyre_helped::keygen::Party]
    Source: 'gyre-helped/src/keygen.rs' -/
structure keygen.Party where
  committee : keygen.Committee
  geo : pack.Geometry
  me : Std.Usize
  task : Array Std.U8 32#usize
  run : Array Std.U8 64#usize
  seed : Array Std.U8 32#usize
  step : keygen.Step
  linking : Option gyre_helped.links.Linking
  links : Option gyre_helped.links.Links
  values : alloc.vec.Vec Std.U32
  dealt : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  circuit : Option (engine.Helper keycircuit.KeyCircuit)
  products : Option (engine.Helper keycircuit.Sigmas)
  dg : Array Std.U8 64#usize
  s : alloc.vec.Vec Std.U32
  rho_points : alloc.vec.Vec Std.U32
  sealed : alloc.vec.Vec Std.U32
  opened : alloc.vec.Vec Std.U32
  form_coin : extension.Ext 16#usize
  products_nonce : Array Std.U8 32#usize
  products_task : Array Std.U8 32#usize
  rho : Array Std.U8 32#usize
  t : alloc.vec.Vec Std.U32
  sigma : alloc.vec.Vec (alloc.vec.Vec (extension.Ext 11#usize))
  «public» : Option key.Public
  kid : Array Std.U8 64#usize
  holder_key : Option key.HolderKey
  helper_key : Option key.HelperKey

/-- [gyre_helped::levels::Use]
    Source: 'gyre-helped/src/levels.rs' -/
@[discriminant isize]
inductive levels.Use where
| Share : levels.Use
| Level : levels.Use
| Pad : levels.Use
| Mask : levels.Use
| MaskPad : levels.Use

/-- [gyre_helped::levels::Refusal]
    Source: 'gyre-helped/src/levels.rs' -/
@[discriminant isize]
inductive levels.Refusal where
| Degree : levels.Refusal
| Lane : levels.Refusal

/-- [gyre_helped::levels::Dealt]
    Source: 'gyre-helped/src/levels.rs' -/
structure levels.Dealt where
  points : alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- [gyre_helped::levels::Form]
    Source: 'gyre-helped/src/levels.rs' -/
structure levels.Form where
  seeds : alloc.vec.Vec Std.Usize
  share : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  level : alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- [gyre_helped::keygen::HandOff]
    Source: 'gyre-helped/src/keygen.rs' -/
structure keygen.HandOff where
  points : alloc.vec.Vec Std.U32
  lists : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  tags : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [gyre_helped::shows::Many]
    Source: 'gyre-helped/src/shows.rs' -/
structure shows.Many (P : Type) where
  parts : alloc.vec.Vec P
  counts : alloc.vec.Vec Std.Usize

/-- [gyre_helped::prepare::Preparer]
    Source: 'gyre-helped/src/prepare.rs' -/
structure prepare.Preparer where
  geo : pack.Geometry
  engine : gyre_helped.engine.Helper (shows.Many circuit.Attempts)
  key : gyre_helped.key.HelperKey

end gyre_helped
