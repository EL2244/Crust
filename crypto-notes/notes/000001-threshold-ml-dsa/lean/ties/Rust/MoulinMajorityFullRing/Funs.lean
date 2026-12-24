-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFullRing.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full_ring

/-- [moulin_majority_full::field::Q]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full_ring.field.Q : Std.U32 := 8380417#u32

/-- [moulin_majority_full::field::P]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full_ring.field.P : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 field.Q)
  let i1 ← 240#u64 * i
  let i2 ← 1#u64 <<< 13#i32
  let i3 ← i1 * i2
  i3 + 1#u64

/-- [moulin_majority_full::ring::integer::RECIPROCAL]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full_ring.ring.integer.RECIPROCAL : Result Std.I64 := do
  let i ← 1#u128 <<< 106#i32
  let i1 ← field.P
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i / i2
  ok (UScalar.hcast .I64 i3)

/-- [moulin_majority_full::ring::integer::HALF]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full_ring.ring.integer.HALF : Result Std.I64 := do
  let i ← field.P
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 - 1#i64
  i2 / 2#i64

/-- [moulin_majority_full::ring::integer::centred]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.centred (x : Std.I128) : Result Std.I64 := do
  let i ← x >>> 40#i32
  let i1 ← lift (IScalar.cast .I64 i)
  let i2 ← lift (IScalar.cast .I128 i1)
  let i3 ← ring.integer.RECIPROCAL
  let i4 ← lift (IScalar.cast .I128 i3)
  let scaled ← lift (core.num.I128.wrapping_mul i2 i4)
  let i5 ← 1#i128 <<< 65#i32
  let i6 ← lift (core.num.I128.wrapping_add scaled i5)
  let i7 ← i6 >>> 66#i32
  let quotient ← lift (IScalar.cast .I64 i7)
  let i8 ← lift (IScalar.cast .I64 x)
  let i9 ← field.P
  let i10 ← lift (UScalar.hcast .I64 i9)
  let i11 ← lift (core.num.I64.wrapping_mul quotient i10)
  let near ← lift (core.num.I64.wrapping_sub i8 i11)
  let i12 ← field.P
  let i13 ← lift (UScalar.hcast .I64 i12)
  let i14 ← ring.integer.HALF
  let i15 ← lift (core.num.I64.wrapping_sub i14 near)
  let i16 ← i15 >>> 63#i32
  let i17 ← lift (i13 &&& i16)
  let near1 ← lift (core.num.I64.wrapping_sub near i17)
  let i18 ← field.P
  let i19 ← lift (UScalar.hcast .I64 i18)
  let i20 ← ring.integer.HALF
  let i21 ← lift (core.num.I64.wrapping_add near1 i20)
  let i22 ← i21 >>> 63#i32
  let i23 ← lift (i19 &&& i22)
  ok (core.num.I64.wrapping_add near1 i23)

/-- [moulin_majority_full::ring::integer::{impl core::clone::Clone for moulin_majority_full::ring::integer::Held}::clone]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreCloneClone.clone
  (self : ring.integer.Held) : Result ring.integer.Held := do
  ok self

/-- Trait implementation: [moulin_majority_full::ring::integer::{impl core::clone::Clone for moulin_majority_full::ring::integer::Held}]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[reducible]
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreCloneClone : core.clone.Clone ring.integer.Held
  := {
  clone := ring.integer.Held.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::ring::integer::{impl core::marker::Copy for moulin_majority_full::ring::integer::Held}]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[reducible]
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreMarkerCopy : core.marker.Copy ring.integer.Held
  := {
  cloneInst := ring.integer.Held.Insts.CoreCloneClone
}

/-- [moulin_majority_full::ring::integer::{impl core::default::Default for moulin_majority_full::ring::integer::Held}::default]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreDefaultDefault.default
  : Result ring.integer.Held := do
  ok (core.default.DefaultI64.default)

/-- Trait implementation: [moulin_majority_full::ring::integer::{impl core::default::Default for moulin_majority_full::ring::integer::Held}]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[reducible]
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreDefaultDefault : core.default.Default
  ring.integer.Held := {
  default := ring.integer.Held.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority_full::ring::integer::{moulin_majority_full::ring::integer::Held}::ZERO]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full_ring.ring.integer.Held.ZERO : ring.integer.Held := 0#i64

/-- [moulin_majority_full::ring::integer::{moulin_majority_full::ring::integer::Held}::of]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.of (x : Std.I64) : Result ring.integer.Held := do
  ok x

/-- [moulin_majority_full::ring::integer::{moulin_majority_full::ring::integer::Held}::integer]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.integer (self : ring.integer.Held) : Result Std.I64 := do
  ok self

/-- [moulin_majority_full::ring::integer::{moulin_majority_full::ring::integer::Held}::times]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.times
  (self : ring.integer.Held) (o : ring.integer.Held) :
  Result ring.integer.Held
  := do
  let i ← lift (IScalar.cast .I128 self)
  let i1 ← lift (IScalar.cast .I128 o)
  let i2 ← lift (core.num.I128.wrapping_mul i i1)
  let i3 ← ring.integer.centred i2
  ok i3

/-- [moulin_majority_full::ring::integer::{moulin_majority_full::ring::integer::Held}::least]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.least
  (self : ring.integer.Held) : Result ring.integer.Held := do
  let i ← lift (IScalar.cast .I128 self)
  let i1 ← ring.integer.centred i
  ok i1

/-- [moulin_majority_full::ring::integer::{impl core::ops::arith::Add<moulin_majority_full::ring::integer::Held, moulin_majority_full::ring::integer::Held> for moulin_majority_full::ring::integer::Held}::add]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add
  (self : ring.integer.Held) (o : ring.integer.Held) :
  Result ring.integer.Held
  := do
  let i ← lift (core.num.I64.wrapping_add self o)
  ok i

/-- Trait implementation: [moulin_majority_full::ring::integer::{impl core::ops::arith::Add<moulin_majority_full::ring::integer::Held, moulin_majority_full::ring::integer::Held> for moulin_majority_full::ring::integer::Held}]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[reducible]
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithAddHeldHeld : core.ops.arith.Add
  ring.integer.Held ring.integer.Held ring.integer.Held := {
  add := ring.integer.Held.Insts.CoreOpsArithAddHeldHeld.add
}

/-- [moulin_majority_full::ring::integer::{impl core::ops::arith::Sub<moulin_majority_full::ring::integer::Held, moulin_majority_full::ring::integer::Held> for moulin_majority_full::ring::integer::Held}::sub]:
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub
  (self : ring.integer.Held) (o : ring.integer.Held) :
  Result ring.integer.Held
  := do
  let i ← lift (core.num.I64.wrapping_sub self o)
  ok i

/-- Trait implementation: [moulin_majority_full::ring::integer::{impl core::ops::arith::Sub<moulin_majority_full::ring::integer::Held, moulin_majority_full::ring::integer::Held> for moulin_majority_full::ring::integer::Held}]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[reducible]
def _root_.moulin_majority_full_ring.ring.integer.Held.Insts.CoreOpsArithSubHeldHeld : core.ops.arith.Sub
  ring.integer.Held ring.integer.Held ring.integer.Held := {
  sub := ring.integer.Held.Insts.CoreOpsArithSubHeldHeld.sub
}

end moulin_majority_full_ring
