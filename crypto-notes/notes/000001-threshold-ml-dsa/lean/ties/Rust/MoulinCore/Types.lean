-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

/-- Trait declaration: [core::ops::arith::Add]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Add (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  add : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Sub]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Sub (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  sub : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Mul]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Mul (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  mul : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Neg]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Neg (Self : Type) (Self_Output : Type) where
  neg : Self → Result Self_Output

/-- Trait declaration: [moulin_core::field::Scalar]
    Source: 'moulin/core/src/field.rs' -/
structure field.Scalar (Self : Type) where
  MODULUS : Result Std.U64
  BITS : Result Std.U32
  ZERO : Result Self
  ONE : Result Self
  coremarkerCopyInst : core.marker.Copy Self
  coredefaultDefaultInst : core.default.Default Self
  corecmpPartialEqInst : core.cmp.PartialEq Self Self
  corecmpEqInst : core.cmp.Eq Self
  coreopsarithAddInst : core.ops.arith.Add Self Self Self
  coreopsarithSubInst : core.ops.arith.Sub Self Self Self
  coreopsarithMulInst : core.ops.arith.Mul Self Self Self
  coreopsarithNegInst : core.ops.arith.Neg Self Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  reduce : Std.U64 → Result Self
  residue : Std.U64 → Result Self
  dot : Slice Self → Slice Self → Result Self
  value : Self → Result Std.U64
  small : Std.I64 → Result Self
  inv : Self → Result Self

/-- Trait declaration: [moulin_core::field::Element]
    Source: 'moulin/core/src/field.rs' -/
structure field.Element (Self : Type) (B : Type) where
  DEGREE : Result Std.Usize
  coremarkerCopyInst : core.marker.Copy Self
  corecmpPartialEqInst : core.cmp.PartialEq Self Self
  coreopsarithAddInst : core.ops.arith.Add Self Self Self
  coreopsarithSubInst : core.ops.arith.Sub Self Self Self
  coreopsarithMulInst : core.ops.arith.Mul Self Self Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  zero : Result Self
  one : Result Self
  read : Slice B → Std.Usize → Result Self
  value : Self → Std.Usize → Result B
  values : Self → Result (Slice B)

/-- Trait declaration: [moulin_core::field::Extended]
    Source: 'moulin/core/src/field.rs' -/
structure field.Extended (Self : Type) (Self_Wide : Type) where
  ScalarInst : field.Scalar Self
  ElementInst : field.Element Self_Wide Self

/-- [moulin_core::field::Fq]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq := Std.U32

/-- [moulin_core::field::F8]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8 := Array field.Fq 8#usize

/-- [moulin_core::field::Fp]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp := Std.U64

/-- [moulin_core::field::F4]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4 := Array field.Fp 4#usize

/-- [moulin_core::secret::Secret]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret (T : Type) := T

/-- Trait declaration: [moulin_core::secret::Wipe]
    Source: 'moulin/core/src/secret.rs' -/
structure secret.Wipe (Self : Type) where
  wipe : Self → Result Self

/-- [moulin_core::field::F3]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3 := Array field.Fp 3#usize

/-- [moulin_core::hash::Stream]
    Source: 'moulin/core/src/hash.rs' -/
structure hash.Stream where
  sponge : hash.Sponge
  held : secret.Secret (alloc.vec.Vec Std.U8)
  «at» : Std.Usize

/-- [moulin_core::fips::Matrix]
    Source: 'moulin/core/src/fips.rs' -/
structure fips.Matrix where
  rho : Array Std.U8 32#usize
  entries : alloc.vec.Vec field.Fq

/-- [moulin_core::fips::Challenge]
    Source: 'moulin/core/src/fips.rs' -/
@[reducible]
def _root_.moulin_core.fips.Challenge := Array field.Fq 256#usize

/-- [moulin_core::pack::Writer]
    Source: 'moulin/core/src/pack.rs' -/
structure pack.Writer where
  pending : Std.U128
  held : Std.U32
  «over» : Std.U128

/-- [moulin_core::pack::Vector]
    Source: 'moulin/core/src/pack.rs' -/
structure pack.Vector where
  count : Std.Usize
  bits : Std.U32
  modulus : Std.U64

/-- [moulin_core::fips::PublicKey]
    Source: 'moulin/core/src/fips.rs' -/
structure fips.PublicKey where
  matrix : fips.Matrix
  t : alloc.vec.Vec field.Fq
  bytes : Array Std.U8 1952#usize

/-- [moulin_core::pack::Reader]
    Source: 'moulin/core/src/pack.rs' -/
structure pack.Reader where
  pending : Std.U128
  held : Std.U32
  «at» : Std.Usize
  start : Std.Usize

/-- [moulin_core::gauss::key::DrawKey]
    Source: 'moulin/core/src/gauss/key.rs' -/
@[reducible]
def _root_.moulin_core.gauss.key.DrawKey := secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_core::gauss::scan::Table]
    Source: 'moulin/core/src/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_core.gauss.scan.Table := alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize))

/-- [moulin_core::gauss::scan::Room]
    Source: 'moulin/core/src/gauss/scan.rs' -/
structure gauss.scan.Room where
  bits : secret.Secret (Array Std.U64 512#usize)
  below : secret.Secret (Array Std.U64 2176#usize)

/-- [moulin_core::gauss::scan::Scan]
    Source: 'moulin/core/src/gauss/scan.rs' -/
structure gauss.scan.Scan where
  streams : hash.Four
  room : gauss.scan.Room
  «at» : Std.Usize

/-- [moulin_core::gauss::scan::SmallScan]
    Source: 'moulin/core/src/gauss/scan.rs' -/
structure gauss.scan.SmallScan where
  streams : hash.Four
  room : gauss.scan.Room
  «at» : Std.Usize

/-- [moulin_core::gauss::widths::Gaussian]
    Source: 'moulin/core/src/gauss/widths.rs' -/
structure gauss.widths.Gaussian where
  draws : Std.Usize
  extra : Std.U64

/-- [moulin_core::hash::Span]
    Source: 'moulin/core/src/hash.rs' -/
structure hash.Span where
  start : Std.Usize
  «end» : Std.Usize

/-- [moulin_core::ntt::Roots]
    Source: 'moulin/core/src/ntt.rs' -/
structure ntt.Roots where
  twist : Array field.Fp 256#usize
  untwist : Array field.Fp 256#usize
  omega : Array field.Fp 128#usize
  omega_inverse : Array field.Fp 128#usize

/-- [moulin_core::params::KeyDist]
    Source: 'moulin/core/src/params.rs' -/
@[discriminant isize]
inductive params.KeyDist where
| Fips204 : params.KeyDist
| Wide : params.KeyDist

/-- [moulin_core::params::Params]
    Source: 'moulin/core/src/params.rs' -/
structure params.Params where
  id : Std.U32
  signers : Std.U32
  key : params.KeyDist
  scales : Array Std.I64 2#usize
  lifts : Array Std.U64 2#usize
  widths : Array Std.U64 2#usize
  caps : Array Std.U64 2#usize
  window : Array Std.U64 2#usize
  margin : Std.I32
  dithers : Array gauss.widths.Gaussian 2#usize

/-- [moulin_core::pick::OffsetTable]
    Source: 'moulin/core/src/pick.rs' -/
structure pick.OffsetTable where
  rows : alloc.vec.Vec (Array Std.U16 768#usize)

/-- [moulin_core::pick::Pick]
    Source: 'moulin/core/src/pick.rs' -/
structure pick.Pick where
  offset : Std.Usize
  w1 : alloc.vec.Vec Std.U8
  ctilde : Array Std.U8 48#usize
  c : Array Std.I64 256#usize
  cc : Array Std.I64 256#usize

/-- [moulin_core::shamir::Fit]
    Source: 'moulin/core/src/shamir.rs' -/
structure shamir.Fit (F : Type) where
  parties : Std.Usize
  weights : alloc.vec.Vec (alloc.vec.Vec F)
  opens : Std.Usize

/-- [moulin_core::statistic::Gram]
    Source: 'moulin/core/src/statistic.rs' -/
@[discriminant isize]
inductive statistic.Gram where
| Scaled : statistic.Gram
| ScaleFree : statistic.Gram

end moulin_core
