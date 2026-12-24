-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.PingoHelped.Funs
import Rust.PingoKeys.Funs
import Rust.PingoParts.Funs
import Rust.PingoHelpedKeys.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::attempt::Fixed]
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
structure dealt.attempt.Fixed where
  base : pingo.latent.Fixed
  u : Array Std.U32 2#usize

/-- [glaze_helped::dealt::attempt::Twist]
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
structure dealt.attempt.Twist where
  shifts : Array Std.U32 2#usize
  rotation : pingo.latent.Twist

/-- [glaze_helped::dealt::wedge::Table]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
structure dealt.wedge.Table where
  starts : alloc.vec.Vec Std.U32
  moves : alloc.vec.Vec (Std.U32 × Std.U8)

/-- [glaze_helped::dealt::wedge::Wedge]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
structure dealt.wedge.Wedge (C : Type) (Clause0_Scalar : Type) (Clause0_Ready :
  Type) (Clause0_Sum : Type) where
  t : Std.Usize
  dealer : Std.Usize
  s : Std.Usize
  a : Std.Usize
  symbols : alloc.vec.Vec Std.Usize
  points : alloc.vec.Vec Clause0_Scalar
  below : alloc.vec.Vec Clause0_Scalar
  columns : alloc.vec.Vec Clause0_Scalar
  low : dealt.wedge.Table

/-- [glaze_helped::dealt::deal::Side]
    Source: 'glaze/helped/src/dealt/deal.rs' -/
structure dealt.deal.Side (C : Type) (Clause0_Scalar : Type) (Clause0_Ready :
  Type) (Clause0_Sum : Type) where
  count : Std.Usize
  input : alloc.vec.Vec Std.U8
  readers : alloc.vec.Vec Std.Usize
  runs : alloc.vec.Vec ((dealt.wedge.Wedge C Clause0_Scalar Clause0_Ready
    Clause0_Sum) × Std.Usize)

/-- Trait declaration: [glaze_helped::dealt::wedge::Wiped]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
structure dealt.wedge.Wiped (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeZeroizeInst : zeroize.Zeroize Self

/-- Trait declaration: [glaze_helped::dealt::wedge::Public]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
structure dealt.wedge.Public (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self

/-- Trait declaration: [glaze_helped::dealt::wedge::Cell]
    Source: 'glaze/helped/src/dealt/wedge.rs' -/
structure dealt.wedge.Cell (Self : Type) (Self_Scalar : Type) (Self_Ready :
  Type) (Self_Sum : Type) where
  ZERO : Result Self
  ORIGIN : Result Self_Scalar
  UNIT : Result Self_Scalar
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeZeroizeInst : zeroize.Zeroize Self
  PublicInst : dealt.wedge.Public Self_Scalar
  WipedInst : dealt.wedge.Wiped Self_Sum
  plus : Self → Self → Result Self
  minus : Self → Self → Result Self
  ready : Self → Result Self_Ready
  apply : Self_Ready → Self_Scalar → Result Self
  «open» : Self → Result Self_Sum
  gather : Self_Sum → Self_Ready → Self_Scalar → Result Self_Sum
  close : Self_Sum → Result Self
  point : Std.Usize → Result Self_Scalar
  neg : Self_Scalar → Result Self_Scalar
  gap : Self_Scalar → Self_Scalar → Result Self_Scalar
  product : Self_Scalar → Self_Scalar → Result Self_Scalar
  inverse : Self_Scalar → Result Self_Scalar

/-- [glaze_helped::dealt::fp::Fp]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Fp := Std.U128

/-- [glaze_helped::dealt::fp::Loose]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Loose := Std.U128

/-- [glaze_helped::dealt::deal::Deal]
    Source: 'glaze/helped/src/dealt/deal.rs' -/
structure dealt.deal.Deal where
  label : alloc.vec.Vec Std.U8
  dealer : Std.Usize
  residues : Std.Usize
  small : Std.Usize
  t : Std.Usize
  prime : dealt.deal.Side dealt.fp.Fp dealt.fp.Fp dealt.fp.Fp dealt.fp.Loose
  binary : dealt.deal.Side (Array Std.U64 5#usize) Std.U8 (Array (Array Std.U64
    5#usize) 12#usize) (Array Std.U64 5#usize)

/-- [glaze_helped::dealt::deal::Made]
    Source: 'glaze/helped/src/dealt/deal.rs' -/
structure dealt.deal.Made where
  listing : alloc.vec.Vec Std.U8
  root : Array Std.U8 64#usize
  zero : alloc.vec.Vec dealt.fp.Fp
  own : alloc.vec.Vec dealt.fp.Fp
  own_small : alloc.vec.Vec Std.U8

/-- [glaze_helped::dealt::deal::Points]
    Source: 'glaze/helped/src/dealt/deal.rs' -/
structure dealt.deal.Points where
  residues : alloc.vec.Vec dealt.fp.Fp
  small : alloc.vec.Vec Std.U8

/-- [glaze_helped::dealt::deal::Drafts]
    Source: 'glaze/helped/src/dealt/deal.rs' -/
structure dealt.deal.Drafts where
  me : Std.Usize
  points : dealt.deal.Points

/-- [glaze_helped::dealt::gf::Big]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Big := Array Std.U64 5#usize

/-- [glaze_helped::dealt::engine::check::Weights]
    Source: 'glaze/helped/src/dealt/engine/check.rs' -/
structure dealt.engine.check.Weights where
  near : alloc.vec.Vec dealt.gf.Big
  columns : alloc.vec.Vec (Array Std.U64 256#usize)
  stream : mldsa.keccak.Stream

/-- [glaze_helped::dealt::engine::wire::Wire]
    Source: 'glaze/helped/src/dealt/engine/wire.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.engine.wire.Wire := alloc.vec.Vec Std.U64

/-- [glaze_helped::dealt::engine::check::Line]
    Source: 'glaze/helped/src/dealt/engine/check.rs' -/
structure dealt.engine.check.Line where
  products : alloc.vec.Vec (dealt.engine.wire.Wire × dealt.engine.wire.Wire)
  rest : dealt.engine.wire.Wire
  shown : alloc.vec.Vec Std.U64
  holds : Bool

/-- [glaze_helped::dealt::engine::check::Batch]
    Source: 'glaze/helped/src/dealt/engine/check.rs' -/
structure dealt.engine.check.Batch where
  count : Std.Usize
  entries : Std.Usize
  blocks : Std.Usize
  size : Std.Usize
  weights : dealt.engine.check.Weights
  far : alloc.vec.Vec dealt.gf.Big
  left : dealt.engine.wire.Wire
  right : dealt.engine.wire.Wire
  tail : zeroize.Zeroizing (Array (Array (Array dealt.gf.Big 5#usize) 2#usize)
    3#usize)
  cross : zeroize.Zeroizing (alloc.vec.Vec dealt.gf.Big)
  first : alloc.vec.Vec dealt.gf.Big
  z : zeroize.Zeroizing dealt.gf.Big

/-- [glaze_helped::dealt::engine::check::Whole]
    Source: 'glaze/helped/src/dealt/engine/check.rs' -/
structure dealt.engine.check.Whole where
  x : alloc.vec.Vec (Array dealt.gf.Big 5#usize)
  y : alloc.vec.Vec (Array dealt.gf.Big 5#usize)
  z : zeroize.Zeroizing dealt.gf.Big

/-- [glaze_helped::dealt::engine::check::Claim]
    Source: 'glaze/helped/src/dealt/engine/check.rs' -/
inductive dealt.engine.check.Claim where
| Bits : dealt.engine.check.Batch → dealt.engine.check.Claim
| Whole : dealt.engine.check.Whole → dealt.engine.check.Claim
def _root_.glaze_helped.dealt.engine.check.Claim.read_discriminant (x : dealt.engine.check.Claim) : Std.Isize :=
  match x with
  | dealt.engine.check.Claim.Bits .. => 0#isize
  | dealt.engine.check.Claim.Whole .. => 1#isize
instance dealt.engine.check.Claim.discriminant : Discriminant (dealt.engine.check.Claim) Std.Isize := ⟨dealt.engine.check.Claim.read_discriminant⟩

/-- [glaze_helped::dealt::engine::circuit::Output]
    Source: 'glaze/helped/src/dealt/engine/circuit.rs' -/
structure dealt.engine.circuit.Output where
  products : alloc.vec.Vec (dealt.engine.wire.Wire × dealt.engine.wire.Wire)
  linear : dealt.engine.wire.Wire
  out : Option Std.Usize

/-- [glaze_helped::dealt::engine::circuit::Circuit]
    Source: 'glaze/helped/src/dealt/engine/circuit.rs' -/
structure dealt.engine.circuit.Circuit where
  row : pingo.params.Row
  far : Std.Usize
  words : Std.Usize
  wires : alloc.vec.Vec dealt.engine.wire.Wire
  shown : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [glaze_helped::dealt::engine::supply::Points]
    Source: 'glaze/helped/src/dealt/engine/supply.rs' -/
structure dealt.engine.supply.Points where
  owned : alloc.vec.Vec dealt.engine.wire.Wire
  plain : dealt.engine.wire.Wire
  whole : dealt.engine.wire.Wire

/-- [glaze_helped::dealt::groups::Groups]
    Source: 'glaze/helped/src/dealt/groups.rs' -/
structure dealt.groups.Groups where
  set : alloc.vec.Vec Std.Usize
  me : Std.Usize
  a : Std.Usize
  groups : alloc.vec.Vec Std.U32
  seeds : alloc.vec.Vec (Array Std.U8 32#usize)

/-- [glaze_helped::dealt::engine::Parts]
    Source: 'glaze/helped/src/dealt/engine.rs' -/
structure dealt.engine.Parts where
  d : pingo.params.Derived
  keys : dealt.groups.Groups

/-- [glaze_helped::dealt::engine::Passed]
    Source: 'glaze/helped/src/dealt/engine.rs' -/
structure dealt.engine.Passed where
  coins : pingo.engine.Coins
  own : alloc.vec.Vec Std.U8
  points : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [glaze_helped::dealt::engine::Stage]
    Source: 'glaze/helped/src/dealt/engine.rs' -/
inductive dealt.engine.Stage where
| Deal : dealt.engine.Stage
| Circuit :
  dealt.engine.circuit.Circuit →
  alloc.vec.Vec (dealt.engine.circuit.Output × dealt.engine.wire.Wire) →
  alloc.vec.Vec dealt.engine.check.Line →
  dealt.engine.Stage
| Check : dealt.engine.check.Claim → dealt.engine.Stage
| Spent : dealt.engine.Stage
def _root_.glaze_helped.dealt.engine.Stage.read_discriminant (x : dealt.engine.Stage) : Std.Isize :=
  match x with
  | dealt.engine.Stage.Deal .. => 0#isize
  | dealt.engine.Stage.Circuit .. => 1#isize
  | dealt.engine.Stage.Check .. => 2#isize
  | dealt.engine.Stage.Spent .. => 3#isize
instance dealt.engine.Stage.discriminant : Discriminant (dealt.engine.Stage) Std.Isize := ⟨dealt.engine.Stage.read_discriminant⟩

/-- [glaze_helped::dealt::engine::Engine]
    Source: 'glaze/helped/src/dealt/engine.rs' -/
structure dealt.engine.Engine where
  layout : pingo.engine.Layout
  round : Std.Usize
  g : Array Std.U8 64#usize
  points : dealt.engine.supply.Points
  own : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  given : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  taken : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  form : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  entry : alloc.vec.Vec Std.U8
  «at» : Std.Usize
  masked : alloc.vec.Vec Std.U16
  stage : dealt.engine.Stage

/-- [glaze_helped::dealt::engine::Next]
    Source: 'glaze/helped/src/dealt/engine.rs' -/
inductive dealt.engine.Next where
| Send : dealt.engine.Engine → alloc.vec.Vec Std.U8 → dealt.engine.Next
| Pass : dealt.engine.Passed → dealt.engine.Next
def _root_.glaze_helped.dealt.engine.Next.read_discriminant (x : dealt.engine.Next) : Std.Isize :=
  match x with
  | dealt.engine.Next.Send .. => 0#isize
  | dealt.engine.Next.Pass .. => 1#isize
instance dealt.engine.Next.discriminant : Discriminant (dealt.engine.Next) Std.Isize := ⟨dealt.engine.Next.read_discriminant⟩

/-- [glaze_helped::dealt::engine::Relay]
    Source: 'glaze/helped/src/dealt/engine.rs' -/
structure dealt.engine.Relay where
  row : pingo.params.Row
  a : Std.Usize
  layout : pingo.engine.Layout
  round : Std.Usize
  g : Array Std.U8 64#usize
  shown : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [glaze_helped::dealt::engine::Replies]
    Source: 'glaze/helped/src/dealt/engine.rs' -/
inductive dealt.engine.Replies where
| Each : alloc.vec.Vec (alloc.vec.Vec Std.U8) → dealt.engine.Replies
| Last :
  alloc.vec.Vec (alloc.vec.Vec Std.U8) →
  pingo.engine.Coins →
  dealt.engine.Replies
def _root_.glaze_helped.dealt.engine.Replies.read_discriminant (x : dealt.engine.Replies) : Std.Isize :=
  match x with
  | dealt.engine.Replies.Each .. => 0#isize
  | dealt.engine.Replies.Last .. => 1#isize
instance dealt.engine.Replies.discriminant : Discriminant (dealt.engine.Replies) Std.Isize := ⟨dealt.engine.Replies.read_discriminant⟩

/-- [glaze_helped::dealt::fp::Ext]
    Source: 'glaze/helped/src/dealt/fp.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fp.Ext := Array dealt.fp.Fp 3#usize

/-- [glaze_helped::dealt::fold::Claim]
    Source: 'glaze/helped/src/dealt/fold.rs' -/
structure dealt.fold.Claim where
  x : alloc.vec.Vec dealt.fp.Ext
  y : alloc.vec.Vec dealt.fp.Ext
  z : dealt.fp.Ext

/-- [glaze_helped::dealt::gf::Sum]
    Source: 'glaze/helped/src/dealt/gf.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.gf.Sum := Array Std.U128 9#usize

/-- [glaze_helped::dealt::relation::rows::Scale]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
structure dealt.relation.rows.Scale where
  b0 : Std.I64
  bits : Std.U32

/-- [glaze_helped::dealt::link::Statement]
    Source: 'glaze/helped/src/dealt/link.rs' -/
structure dealt.link.Statement where
  tr : Array Std.U8 64#usize
  party : Std.Usize
  root : Array Std.U8 64#usize
  pool : Slice Std.U8

/-- [glaze_helped::dealt::link::Tests]
    Source: 'glaze/helped/src/dealt/link.rs' -/
def _root_.glaze_helped.dealt.link.Tests := mldsa.keccak.Stream × alloc.vec.Vec Std.U8

/-- [glaze_helped::dealt::relation::rows::Drawn]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
structure dealt.relation.rows.Drawn where
  masked : alloc.vec.Vec Std.U8
  sums : alloc.vec.Vec Std.U8
  h : Array Std.U8 64#usize

/-- [glaze_helped::dealt::relation::rows::Entries]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
structure dealt.relation.rows.Entries where
  s : mldsa.keccak.Stream
  block : Array Std.U8 136#usize
  «at» : Std.Usize

/-- [glaze_helped::dealt::link::Body]
    Source: 'glaze/helped/src/dealt/link.rs' -/
structure dealt.link.Body where
  m : Std.Usize
  bytes : alloc.vec.Vec Std.U8
  masked : alloc.vec.Vec dealt.fp.Fp
  sums : alloc.vec.Vec Std.I64
  folding : alloc.vec.Vec dealt.fp.Ext

/-- [glaze_helped::dealt::relation::rows::Halves]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Halves := alloc.vec.Vec Std.I64 × alloc.vec.Vec Std.I64

/-- [glaze_helped::dealt::relation::Numbers]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
structure dealt.relation.Numbers where
  b : Std.I64
  half : Std.I64
  theta : Std.I64

/-- [glaze_helped::dealt::relation::Statement]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
structure dealt.relation.Statement where
  «name» : Slice Std.U8
  c : Array Std.I64 256#usize
  rotation : Slice Std.I32
  shifts : Array Std.U32 2#usize
  sent : Std.U16
  chi : Std.U16

/-- [glaze_helped::dealt::relation::Witness]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
structure dealt.relation.Witness where
  a : Array Std.I64 257#usize
  u : Array Std.U32 2#usize
  shell : Std.Usize
  radius : Std.I64
  kappa : Array Std.I64 128#usize
  score : Std.I64
  mask : Std.U16
  twins : Std.U16

/-- [glaze_helped::dealt::relation::Body]
    Source: 'glaze/helped/src/dealt/relation.rs' -/
structure dealt.relation.Body where
  bytes : alloc.vec.Vec Std.U8
  masked : alloc.vec.Vec dealt.fp.Fp
  sums : alloc.vec.Vec Std.I64
  folding : alloc.vec.Vec dealt.fp.Ext

end glaze_helped
