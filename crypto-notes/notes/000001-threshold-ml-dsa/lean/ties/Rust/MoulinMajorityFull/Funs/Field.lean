-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.CoreSrcOpsArith
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::field::if_negative]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.if_negative (x : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let i ← x >>> 62#i32
  let i1 ← lift (core.num.U64.wrapping_sub 0#u64 i)
  ok (m &&& i1)

/-- [moulin_majority_full::field::Q]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.Q : Std.U32 := 8380417#u32

/-- [moulin_majority_full::field::P]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.P : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 field.Q)
  let i1 ← 240#u64 * i
  let i2 ← 1#u64 <<< 13#i32
  let i3 ← i1 * i2
  i3 + 1#u64

/-- [moulin_majority_full::field::less_p]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.less_p (x : Std.U64) : Result Std.U64 := do
  let i ← field.P
  let y ← lift (core.num.U64.wrapping_sub x i)
  let i1 ← field.P
  let i2 ← field.if_negative y i1
  ok (core.num.U64.wrapping_add y i2)

/-- [moulin_majority_full::field::BARRETT]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.BARRETT : Result Std.U64 := do
  let i ← 1#u128 <<< 104#i32
  let i1 ← field.P
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i / i2
  ok (UScalar.cast .U64 i3)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::reduce_wide]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.reduce_wide (x : Std.U128) : Result field.Fp := do
  let i ← x >>> 40#i32
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← field.BARRETT
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← i2 * i4
  let i6 ← i5 >>> 64#i32
  let estimate ← lift (UScalar.cast .U64 i6)
  let i7 ← lift (UScalar.cast .U64 x)
  let i8 ← field.P
  let i9 ← lift (core.num.U64.wrapping_mul estimate i8)
  let i10 ← lift (core.num.U64.wrapping_sub i7 i9)
  let i11 ← field.less_p i10
  ok i11

/-- [moulin_majority_full::field::{impl core::ops::arith::Mul<moulin_majority_full::field::Fp, moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}::mul]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithMulFpFp.mul
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let i ← lift (UScalar.cast .U128 self)
  let i1 ← lift (UScalar.cast .U128 o)
  let i2 ← i * i1
  field.Fp.reduce_wide i2

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::ONE]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.Fp.ONE : field.Fp := 1#u64

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::pow]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fp.pow_loop.body
  (self : field.Fp) (e : Std.U64) (r : field.Fp) (i : Std.U32) :
  Result (ControlFlow (field.Fp × Std.U32) field.Fp)
  := do
  if i > 0#u32
  then
    let i1 ← i - 1#u32
    let i2 ← e >>> i1
    let i3 ← lift (i2 &&& 1#u64)
    if i3 = 1#u64
    then
      let f ← field.Fp.Insts.CoreOpsArithMulFpFp.mul r r
      let r1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f self
      ok (cont (r1, i1))
    else let r1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul r r
         ok (cont (r1, i1))
  else ok (done r)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::pow]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fp.pow_loop
  (self : field.Fp) (e : Std.U64) (r : field.Fp) (i : Std.U32) :
  Result field.Fp
  := do
  loop
    (fun (r1, i1) => field.Fp.pow_loop.body self e r1 i1)
    (r, i)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::pow]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.pow (self : field.Fp) (e : Std.U64) : Result field.Fp := do
  let i ← lift (core.num.U64.leading_zeros e)
  let i1 ← core.num.U64.BITS - i
  field.Fp.pow_loop self e field.Fp.ONE i1

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inv]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.inv (self : field.Fp) : Result field.Fp := do
  let i ← field.P
  let i1 ← i - 2#u64
  field.Fp.pow self i1

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::inv]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.inv
  (self : field.Fp) : Result field.Fp := do
  field.Fp.inv self

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::from_i64]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.from_i64 (x : Std.I64) : Result field.Fp := do
  let i ← field.P
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← x % i1
  let i3 ← field.P
  let i4 ← lift (UScalar.hcast .I64 i3)
  let i5 ← i2 + i4
  let i6 ← field.P
  let i7 ← lift (UScalar.hcast .I64 i6)
  let i8 ← i5 % i7
  let i9 ← lift (IScalar.hcast .U64 i8)
  ok i9

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::small]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.small
  (x : Std.I64) : Result field.Fp := do
  field.Fp.from_i64 x

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::value]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.value
  (self : field.Fp) : Result Std.U64 := do
  ok self

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::times]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.times (self : field.Fp) (o : field.Fp) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U128 self)
  let i1 ← lift (UScalar.cast .U128 o)
  i * i1

/-- [moulin_majority_full::field::WORD]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.WORD : Result Std.U128 := do
  let i ← 1#u128 <<< 64#i32
  let i1 ← field.P
  let i2 ← lift (UScalar.cast .U128 i1)
  i % i2

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::reduce_sum]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.reduce_sum (x : Std.U128) : Result field.Fp := do
  let i ← x >>> 64#i32
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← field.WORD
  let i4 ← i2 * i3
  let i5 ← lift (UScalar.cast .U64 x)
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← lift (core.num.U128.wrapping_add i4 i6)
  field.Fp.reduce_wide i7

/-- [moulin_majority_full::field::shorter]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.shorter
  {F : Type} (a : Slice F) (b : Slice F) : Result Std.Usize := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i < i1
  then ok (Slice.len a)
  else ok (Slice.len b)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::dot]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fp.dot_loop.body
  (a : Slice field.Fp) (b : Slice field.Fp) (count : Std.Usize)
  (sum : Std.U128) (i : Std.Usize) :
  Result (ControlFlow (Std.U128 × Std.Usize) Std.U128)
  := do
  if i < count
  then
    let f ← Slice.index_usize a i
    let f1 ← Slice.index_usize b i
    let i1 ← field.Fp.times f f1
    let sum1 ← lift (core.num.U128.wrapping_add sum i1)
    let i2 ← i + 1#usize
    ok (cont (sum1, i2))
  else ok (done sum)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::dot]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fp.dot_loop
  (a : Slice field.Fp) (b : Slice field.Fp) (count : Std.Usize)
  (sum : Std.U128) (i : Std.Usize) :
  Result Std.U128
  := do
  loop
    (fun (sum1, i1) => field.Fp.dot_loop.body a b count sum1 i1)
    (sum, i)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::dot]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.dot
  (a : Slice field.Fp) (b : Slice field.Fp) : Result field.Fp := do
  let count ← field.shorter a b
  let sum ← field.Fp.dot_loop a b count 0#u128 0#usize
  field.Fp.reduce_sum sum

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::dot]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.dot
  (a : Slice field.Fp) (b : Slice field.Fp) : Result field.Fp := do
  field.Fp.dot a b

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::residue]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.residue
  (x : Std.U64) : Result field.Fp := do
  ok x

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::reduce]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.reduce (x : Std.U64) : Result field.Fp := do
  let i ← lift (UScalar.cast .U128 x)
  field.Fp.reduce_wide i

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::reduce]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.reduce
  (x : Std.U64) : Result field.Fp := do
  field.Fp.reduce x

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::ONE]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.ONE : field.Fp := 1#u64

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::ZERO]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.ZERO : field.Fp := 0#u64

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::BITS]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS : Std.U32 := 44#u32

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}::MODULUS]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS : Result Std.U64 :=
  field.P

/-- [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Fp, moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}::sub]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithSubFpFp.sub
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let x ← lift (core.num.U64.wrapping_sub self o)
  let i ← field.P
  let i1 ← field.if_negative x i
  let i2 ← lift (core.num.U64.wrapping_add x i1)
  ok i2

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::ZERO]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.Fp.ZERO : field.Fp := 0#u64

/-- [moulin_majority_full::field::{impl core::ops::arith::Neg<moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}::neg]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithNegFp.neg
  (self : field.Fp) : Result field.Fp := do
  field.Fp.Insts.CoreOpsArithSubFpFp.sub field.Fp.ZERO self

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Neg<moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithNegFp : core.ops.arith.Neg field.Fp field.Fp
  := {
  neg := field.Fp.Insts.CoreOpsArithNegFp.neg
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Mul<moulin_majority_full::field::Fp, moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithMulFpFp : core.ops.arith.Mul field.Fp field.Fp
  field.Fp := {
  mul := field.Fp.Insts.CoreOpsArithMulFpFp.mul
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Fp, moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithSubFpFp : core.ops.arith.Sub field.Fp field.Fp
  field.Fp := {
  sub := field.Fp.Insts.CoreOpsArithSubFpFp.sub
}

/-- [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Fp, moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}::add]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithAddFpFp.add
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let i ← lift (core.num.U64.wrapping_add self o)
  let i1 ← field.less_p i
  ok i1

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Fp, moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreOpsArithAddFpFp : core.ops.arith.Add field.Fp field.Fp
  field.Fp := {
  add := field.Fp.Insts.CoreOpsArithAddFpFp.add
}

/-- [moulin_majority_full::field::{impl core::default::Default for moulin_majority_full::field::Fp}::default]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreDefaultDefault.default : Result field.Fp := do
  ok (core.default.DefaultU64.default)

/-- Trait implementation: [moulin_majority_full::field::{impl core::default::Default for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreDefaultDefault : core.default.Default field.Fp := {
  default := field.Fp.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority_full::field::{impl core::clone::Clone for moulin_majority_full::field::Fp}::clone]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreCloneClone.clone
  (self : field.Fp) : Result field.Fp := do
  ok self

/-- Trait implementation: [moulin_majority_full::field::{impl core::clone::Clone for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreCloneClone : core.clone.Clone field.Fp := {
  clone := field.Fp.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::marker::Copy for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreMarkerCopy : core.marker.Copy field.Fp := {
  cloneInst := field.Fp.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::field::{impl zeroize::DefaultIsZeroes for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.Fp
  := {
  coremarkerCopyInst := field.Fp.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fp.Insts.CoreDefaultDefault
}

/-- [moulin_majority_full::field::{impl core::cmp::Eq for moulin_majority_full::field::Fp}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Fp) : Result Unit := do
  ok ()

/-- [moulin_majority_full::field::{impl core::cmp::PartialEq<moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}::eq]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.Insts.CoreCmpPartialEqFp.eq
  (self : field.Fp) (other : field.Fp) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [moulin_majority_full::field::{impl core::cmp::PartialEq<moulin_majority_full::field::Fp> for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
impl_def field.Fp.Insts.CoreCmpPartialEqFp : core.cmp.PartialEq field.Fp
  field.Fp := {
  eq := field.Fp.Insts.CoreCmpPartialEqFp.eq
  ne := core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::cmp::Eq for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.CoreCmpEq : core.cmp.Eq field.Fp := {
  partialEqInst := field.Fp.Insts.CoreCmpPartialEqFp
  assert_fields_are_eq := field.Fp.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldScalar : field.Scalar field.Fp := {
  MODULUS := field.Fp.Insts.Moulin_majority_fullFieldScalar.MODULUS
  BITS := ok field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS
  ZERO := ok field.Fp.Insts.Moulin_majority_fullFieldScalar.ZERO
  ONE := ok field.Fp.Insts.Moulin_majority_fullFieldScalar.ONE
  coremarkerCopyInst := field.Fp.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fp.Insts.CoreDefaultDefault
  corecmpPartialEqInst := field.Fp.Insts.CoreCmpPartialEqFp
  corecmpEqInst := field.Fp.Insts.CoreCmpEq
  coreopsarithAddInst := field.Fp.Insts.CoreOpsArithAddFpFp
  coreopsarithSubInst := field.Fp.Insts.CoreOpsArithSubFpFp
  coreopsarithMulInst := field.Fp.Insts.CoreOpsArithMulFpFp
  coreopsarithNegInst := field.Fp.Insts.CoreOpsArithNegFp
  zeroizeDefaultIsZeroesInst := field.Fp.Insts.ZeroizeDefaultIsZeroes
  reduce := field.Fp.Insts.Moulin_majority_fullFieldScalar.reduce
  residue := field.Fp.Insts.Moulin_majority_fullFieldScalar.residue
  dot := field.Fp.Insts.Moulin_majority_fullFieldScalar.dot
  value := field.Fp.Insts.Moulin_majority_fullFieldScalar.value
  small := field.Fp.Insts.Moulin_majority_fullFieldScalar.small
  inv := field.Fp.Insts.Moulin_majority_fullFieldScalar.inv
}

/-- [moulin_majority_full::field::plus_q_if_negative]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.plus_q_if_negative (x : Std.U64) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 field.Q)
  let i1 ← field.if_negative x i
  let i2 ← lift (core.num.U64.wrapping_add x i1)
  let i3 ← lift (UScalar.cast .U32 i2)
  ok i3

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::reduce]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.reduce (x : Std.U64) : Result field.Fq := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← lift (UScalar.cast .U64 field.Q)
  let i2 ← core.num.U64.MAX / i1
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i * i3
  let i5 ← i4 >>> 64#i32
  let k ← lift (UScalar.cast .U64 i5)
  let i6 ← lift (UScalar.cast .U64 field.Q)
  let i7 ← lift (core.num.U64.wrapping_mul k i6)
  let i8 ← lift (core.num.U64.wrapping_sub x i7)
  let i9 ← lift (UScalar.cast .U64 field.Q)
  let i10 ← lift (core.num.U64.wrapping_sub i8 i9)
  field.plus_q_if_negative i10

/-- [moulin_majority_full::field::{impl core::ops::arith::Mul<moulin_majority_full::field::Fq, moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}::mul]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithMulFqFq.mul
  (self : field.Fq) (o : field.Fq) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 self)
  let i1 ← lift (UScalar.cast .U64 o)
  let i2 ← i * i1
  field.Fq.reduce i2

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::ONE]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.Fq.ONE : field.Fq := 1#u32

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::pow]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fq.pow_loop.body
  (self : field.Fq) (e : Std.U32) (r : field.Fq) (i : Std.U32) :
  Result (ControlFlow (field.Fq × Std.U32) field.Fq)
  := do
  if i > 0#u32
  then
    let i1 ← i - 1#u32
    let i2 ← e >>> i1
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let f ← field.Fq.Insts.CoreOpsArithMulFqFq.mul r r
      let r1 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul f self
      ok (cont (r1, i1))
    else let r1 ← field.Fq.Insts.CoreOpsArithMulFqFq.mul r r
         ok (cont (r1, i1))
  else ok (done r)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::pow]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fq.pow_loop
  (self : field.Fq) (e : Std.U32) (r : field.Fq) (i : Std.U32) :
  Result field.Fq
  := do
  loop
    (fun (r1, i1) => field.Fq.pow_loop.body self e r1 i1)
    (r, i)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::pow]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.pow (self : field.Fq) (e : Std.U32) : Result field.Fq := do
  let i ← lift (core.num.U32.leading_zeros e)
  let i1 ← core.num.U32.BITS - i
  field.Fq.pow_loop self e field.Fq.ONE i1

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::inv]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.inv (self : field.Fq) : Result field.Fq := do
  let i ← field.Q - 2#u32
  field.Fq.pow self i

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::inv]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.inv
  (self : field.Fq) : Result field.Fq := do
  field.Fq.inv self

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::from_i64]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.from_i64 (x : Std.I64) : Result field.Fq := do
  let i ← lift (UScalar.hcast .I64 field.Q)
  let i1 ← x % i
  let i2 ← lift (UScalar.hcast .I64 field.Q)
  let i3 ← i1 + i2
  let i4 ← lift (UScalar.hcast .I64 field.Q)
  let i5 ← i3 % i4
  let i6 ← lift (IScalar.hcast .U32 i5)
  ok i6

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::small]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.small
  (x : Std.I64) : Result field.Fq := do
  field.Fq.from_i64 x

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::value]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.value
  (self : field.Fq) : Result Std.U64 := do
  ok (UScalar.cast .U64 self)

/-- [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Fq, moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}::add]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithAddFqFq.add
  (self : field.Fq) (o : field.Fq) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 self)
  let i1 ← lift (UScalar.cast .U64 o)
  let i2 ← i + i1
  let i3 ← lift (UScalar.cast .U64 field.Q)
  let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
  field.plus_q_if_negative i4

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::dot::BLOCK]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fq.dot.BLOCK : Result Std.Usize := 1#usize <<< 18#i32

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::ZERO]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.Fq.ZERO : field.Fq := 0#u32

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::dot]: loop body 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fq.dot_loop0_loop0.body
  (a : Slice field.Fq) (b : Slice field.Fq) («end» : Std.Usize) (sum : Std.U64)
  (i : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  if i < «end»
  then
    let f ← Slice.index_usize a i
    let i1 ← lift (UScalar.cast .U64 f)
    let f1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U64 f1)
    let i3 ← i1 * i2
    let sum1 ← lift (core.num.U64.wrapping_add sum i3)
    let i4 ← i + 1#usize
    ok (cont (sum1, i4))
  else ok (done sum)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::dot]: loop 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fq.dot_loop0_loop0
  (a : Slice field.Fq) (b : Slice field.Fq) («end» : Std.Usize) (sum : Std.U64)
  (i : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (sum1, i1) => field.Fq.dot_loop0_loop0.body a b «end» sum1 i1)
    (sum, i)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::dot]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fq.dot_loop0.body
  (a : Slice field.Fq) (b : Slice field.Fq) (count : Std.Usize)
  (whole : field.Fq) (start : Std.Usize) :
  Result (ControlFlow (field.Fq × Std.Usize) field.Fq)
  := do
  if start < count
  then
    let i ← count - start
    let i1 ← field.Fq.dot.BLOCK
    let «end» ←
      if i > i1
      then do
           let i2 ← field.Fq.dot.BLOCK
           start + i2
      else ok count
    let sum ← field.Fq.dot_loop0_loop0 a b «end» 0#u64 start
    let f ← field.Fq.reduce sum
    let whole1 ← field.Fq.Insts.CoreOpsArithAddFqFq.add whole f
    ok (cont (whole1, «end»))
  else ok (done whole)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::dot]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fq.dot_loop0
  (a : Slice field.Fq) (b : Slice field.Fq) (count : Std.Usize)
  (whole : field.Fq) (start : Std.Usize) :
  Result field.Fq
  := do
  loop
    (fun (whole1, start1) => field.Fq.dot_loop0.body a b count whole1 start1)
    (whole, start)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::dot]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.dot
  (a : Slice field.Fq) (b : Slice field.Fq) : Result field.Fq := do
  let count ← field.shorter a b
  field.Fq.dot_loop0 a b count field.Fq.ZERO 0#usize

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::dot]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.dot
  (a : Slice field.Fq) (b : Slice field.Fq) : Result field.Fq := do
  field.Fq.dot a b

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::residue]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.residue
  (x : Std.U64) : Result field.Fq := do
  let i ← lift (UScalar.cast .U32 x)
  ok i

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::reduce]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.reduce
  (x : Std.U64) : Result field.Fq := do
  field.Fq.reduce x

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::ONE]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.ONE : field.Fq := 1#u32

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::ZERO]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.ZERO : field.Fq := 0#u32

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::BITS]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS : Std.U32 := 23#u32

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}::MODULUS]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar.MODULUS : Result Std.U64 :=
  ok (UScalar.cast .U64 field.Q)

/-- [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Fq, moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}::sub]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithSubFqFq.sub
  (self : field.Fq) (o : field.Fq) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 self)
  let i1 ← lift (UScalar.cast .U64 o)
  let i2 ← lift (core.num.U64.wrapping_sub i i1)
  field.plus_q_if_negative i2

/-- [moulin_majority_full::field::{impl core::ops::arith::Neg<moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}::neg]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithNegFq.neg
  (self : field.Fq) : Result field.Fq := do
  field.Fq.Insts.CoreOpsArithSubFqFq.sub field.Fq.ZERO self

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Neg<moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithNegFq : core.ops.arith.Neg field.Fq field.Fq
  := {
  neg := field.Fq.Insts.CoreOpsArithNegFq.neg
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Mul<moulin_majority_full::field::Fq, moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithMulFqFq : core.ops.arith.Mul field.Fq field.Fq
  field.Fq := {
  mul := field.Fq.Insts.CoreOpsArithMulFqFq.mul
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Fq, moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithSubFqFq : core.ops.arith.Sub field.Fq field.Fq
  field.Fq := {
  sub := field.Fq.Insts.CoreOpsArithSubFqFq.sub
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Fq, moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreOpsArithAddFqFq : core.ops.arith.Add field.Fq field.Fq
  field.Fq := {
  add := field.Fq.Insts.CoreOpsArithAddFqFq.add
}

/-- [moulin_majority_full::field::{impl core::default::Default for moulin_majority_full::field::Fq}::default]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreDefaultDefault.default : Result field.Fq := do
  ok (core.default.DefaultU32.default)

/-- Trait implementation: [moulin_majority_full::field::{impl core::default::Default for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreDefaultDefault : core.default.Default field.Fq := {
  default := field.Fq.Insts.CoreDefaultDefault.default
}

/-- [moulin_majority_full::field::{impl core::clone::Clone for moulin_majority_full::field::Fq}::clone]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreCloneClone.clone
  (self : field.Fq) : Result field.Fq := do
  ok self

/-- Trait implementation: [moulin_majority_full::field::{impl core::clone::Clone for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreCloneClone : core.clone.Clone field.Fq := {
  clone := field.Fq.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::marker::Copy for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreMarkerCopy : core.marker.Copy field.Fq := {
  cloneInst := field.Fq.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_majority_full::field::{impl zeroize::DefaultIsZeroes for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.Fq
  := {
  coremarkerCopyInst := field.Fq.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fq.Insts.CoreDefaultDefault
}

/-- [moulin_majority_full::field::{impl core::cmp::Eq for moulin_majority_full::field::Fq}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Fq) : Result Unit := do
  ok ()

/-- [moulin_majority_full::field::{impl core::cmp::PartialEq<moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}::eq]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.Insts.CoreCmpPartialEqFq.eq
  (self : field.Fq) (other : field.Fq) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [moulin_majority_full::field::{impl core::cmp::PartialEq<moulin_majority_full::field::Fq> for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
impl_def field.Fq.Insts.CoreCmpPartialEqFq : core.cmp.PartialEq field.Fq
  field.Fq := {
  eq := field.Fq.Insts.CoreCmpPartialEqFq.eq
  ne := core.cmp.PartialEq.ne.trait_default field.Fq.Insts.CoreCmpPartialEqFq
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::cmp::Eq for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.CoreCmpEq : core.cmp.Eq field.Fq := {
  partialEqInst := field.Fq.Insts.CoreCmpPartialEqFq
  assert_fields_are_eq := field.Fq.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_majority_full::field::{impl moulin_majority_full::field::Scalar for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldScalar : field.Scalar field.Fq := {
  MODULUS := field.Fq.Insts.Moulin_majority_fullFieldScalar.MODULUS
  BITS := ok field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS
  ZERO := ok field.Fq.Insts.Moulin_majority_fullFieldScalar.ZERO
  ONE := ok field.Fq.Insts.Moulin_majority_fullFieldScalar.ONE
  coremarkerCopyInst := field.Fq.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fq.Insts.CoreDefaultDefault
  corecmpPartialEqInst := field.Fq.Insts.CoreCmpPartialEqFq
  corecmpEqInst := field.Fq.Insts.CoreCmpEq
  coreopsarithAddInst := field.Fq.Insts.CoreOpsArithAddFqFq
  coreopsarithSubInst := field.Fq.Insts.CoreOpsArithSubFqFq
  coreopsarithMulInst := field.Fq.Insts.CoreOpsArithMulFqFq
  coreopsarithNegInst := field.Fq.Insts.CoreOpsArithNegFq
  zeroizeDefaultIsZeroesInst := field.Fq.Insts.ZeroizeDefaultIsZeroes
  reduce := field.Fq.Insts.Moulin_majority_fullFieldScalar.reduce
  residue := field.Fq.Insts.Moulin_majority_fullFieldScalar.residue
  dot := field.Fq.Insts.Moulin_majority_fullFieldScalar.dot
  value := field.Fq.Insts.Moulin_majority_fullFieldScalar.value
  small := field.Fq.Insts.Moulin_majority_fullFieldScalar.small
  inv := field.Fq.Insts.Moulin_majority_fullFieldScalar.inv
}

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::centred]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.centred (self : field.Fp) : Result Std.I64 := do
  let i ← field.P
  let i1 ← i / 2#u64
  let i2 ← lift (core.num.U64.wrapping_sub i1 self)
  let i3 ← field.P
  let i4 ← field.if_negative i2 i3
  let i5 ← lift (core.num.U64.wrapping_sub self i4)
  ok (UScalar.hcast .I64 i5)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::value]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.value (self : field.Fp) : Result Std.U64 := do
  ok self

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fq}::value]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fq.value (self : field.Fq) : Result Std.U32 := do
  ok self

/-- [moulin_majority_full::field::or_zero]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.or_zero (x : Option field.Fp) : Result field.Fp := do
  match x with
  | none => ok field.Fp.ZERO
  | some x1 => ok x1

/-- [moulin_majority_full::field::TWOS]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.TWOS : Std.U32 := 17#u32

/-- [moulin_majority_full::field::slot_of]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.slot_of (t : Std.U64) : Result Std.Usize := do
  let i ← lift (core.num.U64.wrapping_mul t 11400714819323198485#u64)
  let i1 ← 64#u32 - field.TWOS
  let i2 ← i1 - 1#u32
  let i3 ← i >>> i2
  ok (UScalar.cast .Usize i3)

/-- [moulin_majority_full::field::SLOTS]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.SLOTS : Result Std.Usize := do
  let i ← field.TWOS + 1#u32
  1#usize <<< i

/-- [moulin_majority_full::field::probe]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.probe_loop.body
  (table : Slice (Std.U64 × Std.U64)) (t : Std.U64) (slot : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let (i, _) ← Slice.index_usize table slot
  if i != t
  then
    let (i1, _) ← Slice.index_usize table slot
    if i1 != 0#u64
    then
      let i2 ← slot + 1#usize
      let i3 ← field.SLOTS
      let slot1 ← i2 % i3
      ok (cont slot1)
    else ok (done slot)
  else ok (done slot)

/-- [moulin_majority_full::field::probe]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.probe_loop
  (table : Slice (Std.U64 × Std.U64)) (t : Std.U64) (slot : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun slot1 => field.probe_loop.body table t slot1)
    slot

/-- [moulin_majority_full::field::probe]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.probe
  (table : Slice (Std.U64 × Std.U64)) (t : Std.U64) : Result Std.Usize := do
  let slot ← field.slot_of t
  field.probe_loop table t slot

/-- [moulin_majority_full::field::place]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.place
  (table : Slice (Std.U64 × Std.U64)) (t : field.Fp) (c : field.Fp) :
  Result (Slice (Std.U64 × Std.U64))
  := do
  let slot ← field.probe table t
  Slice.update table slot (t, c)

/-- [moulin_majority_full::field::ODD]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.ODD : Std.U64 := 125706255#u64

/-- [moulin_majority_full::field::inverse_root_table]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.inverse_root_table_loop.body
  (g : field.Fp) (g_inverse : field.Fp)
  (table : alloc.vec.Vec (Std.U64 × Std.U64)) (t : field.Fp) (c : field.Fp)
  (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec (Std.U64 × Std.U64)) × field.Fp ×
    field.Fp × Std.Usize) (alloc.vec.Vec (Std.U64 × Std.U64)))
  := do
  let i ← field.SLOTS
  let i1 ← i / 4#usize
  if k < i1
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut table)
    let s1 ← field.place s t c
    let f ← field.Fp.Insts.CoreOpsArithMulFpFp.mul t g
    let t1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f g
    let c1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul c g_inverse
    let k1 ← k + 1#usize
    let table1 := deref_mut_back s1
    ok (cont (table1, t1, c1, k1))
  else ok (done table)

/-- [moulin_majority_full::field::inverse_root_table]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.inverse_root_table_loop
  (g : field.Fp) (table : alloc.vec.Vec (Std.U64 × Std.U64))
  (g_inverse : field.Fp) (t : field.Fp) (c : field.Fp) (k : Std.Usize) :
  Result (alloc.vec.Vec (Std.U64 × Std.U64))
  := do
  loop
    (fun (table1, t1, c1, k1) => field.inverse_root_table_loop.body g g_inverse
      table1 t1 c1 k1)
    (table, t, c, k)

/-- [moulin_majority_full::field::inverse_root_table]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.inverse_root_table : Result (alloc.vec.Vec (Std.U64 × Std.U64)) := do
  let g ← field.Fp.pow 7#u64 field.ODD
  let i ← field.SLOTS
  let table ←
    alloc.vec.from_elem (BuiltinClone (Std.U64 × Std.U64)) (0#u64, 0#u64) i
  let g_inverse ← field.Fp.inv g
  field.inverse_root_table_loop g table g_inverse field.Fp.ONE field.Fp.ONE
    0#usize

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_root_from]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.inverse_root_from
  (self : field.Fp) (w : field.Fp) : Result (Option field.Fp) := do
  let f ← field.Fp.Insts.CoreOpsArithMulFpFp.mul self w
  let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f w
  let table ← field.inverse_root_table
  let s := alloc.vec.Vec.deref table
  let i ← field.probe s f1
  let (found, c) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U64 ×
      Std.U64)) table i
  if found = f1
  then
    if f1 != 0#u64
    then
      let u ← field.Fp.Insts.CoreOpsArithMulFpFp.mul w c
      let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul u self
      let i1 ← field.P
      let i2 ← i1 / 2#u64
      if f2 > i2
      then let u1 ← field.Fp.Insts.CoreOpsArithNegFp.neg u
           ok (some u1)
      else ok (some u)
    else ok none
  else ok none

/-- [moulin_majority_full::field::HALF]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.HALF : Result Std.U64 := do let i ← field.ODD - 1#u64
                                                                  i / 2#u64

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_root]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.inverse_root (self : field.Fp) : Result (Option field.Fp) := do
  let i ← field.HALF
  let f ← field.Fp.pow self i
  field.Fp.inverse_root_from self f

/-- [moulin_majority_full::field::HALF_TOP]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.HALF_TOP : Std.U32 := 25#u32

/-- [moulin_majority_full::field::half_powers]: loop body 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.half_powers_loop0_loop0.body
  (x : Array field.Fp 8#usize) (odd : Bool) (w : Array field.Fp 8#usize)
  (l : Std.Usize) :
  Result (ControlFlow ((Array field.Fp 8#usize) × Std.Usize) (Array field.Fp
    8#usize))
  := do
  if l < 8#usize
  then
    let f ←
      if odd
      then
        do
        let f1 ← Array.index_usize w l
        let f2 ← Array.index_usize w l
        let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
        let f4 ← Array.index_usize x l
        field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
      else
        do
        let f1 ← Array.index_usize w l
        let f2 ← Array.index_usize w l
        field.Fp.Insts.CoreOpsArithMulFpFp.mul f1 f2
    let a ← Array.update w l f
    let l1 ← l + 1#usize
    ok (cont (a, l1))
  else ok (done w)

/-- [moulin_majority_full::field::half_powers]: loop 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.half_powers_loop0_loop0
  (x : Array field.Fp 8#usize) (w : Array field.Fp 8#usize) (odd : Bool)
  (l : Std.Usize) :
  Result (Array field.Fp 8#usize)
  := do
  loop
    (fun (w1, l1) => field.half_powers_loop0_loop0.body x odd w1 l1)
    (w, l)

/-- [moulin_majority_full::field::half_powers]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.half_powers_loop0.body
  (x : Array field.Fp 8#usize) (w : Array field.Fp 8#usize) (bit : Std.U32) :
  Result (ControlFlow ((Array field.Fp 8#usize) × Std.U32) (Array field.Fp
    8#usize))
  := do
  if bit > 0#u32
  then
    let bit1 ← bit - 1#u32
    let i ← field.HALF
    let i1 ← i >>> bit1
    let i2 ← lift (i1 &&& 1#u64)
    let w1 ← field.half_powers_loop0_loop0 x w (i2 = 1#u64) 0#usize
    ok (cont (w1, bit1))
  else ok (done w)

/-- [moulin_majority_full::field::half_powers]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.half_powers_loop0
  (x : Array field.Fp 8#usize) (w : Array field.Fp 8#usize) (bit : Std.U32) :
  Result (Array field.Fp 8#usize)
  := do
  loop
    (fun (w1, bit1) => field.half_powers_loop0.body x w1 bit1)
    (w, bit)

/-- [moulin_majority_full::field::half_powers]:
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.half_powers
  (x : Array field.Fp 8#usize) : Result (Array field.Fp 8#usize) := do
  field.half_powers_loop0 x x field.HALF_TOP

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_roots]: loop body 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fp.inverse_roots_loop0_loop0.body
  (x : Array field.Fp 8#usize) (w : Array field.Fp 8#usize)
  (roots : alloc.vec.Vec field.Fp) (l : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec field.Fp) × Std.Usize) (alloc.vec.Vec
    field.Fp))
  := do
  if l < 8#usize
  then
    let f ← Array.index_usize x l
    let f1 ← Array.index_usize w l
    let o ← field.Fp.inverse_root_from f f1
    let f2 ← field.or_zero o
    let roots1 ← alloc.vec.Vec.push roots f2
    let l1 ← l + 1#usize
    ok (cont (roots1, l1))
  else ok (done roots)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_roots]: loop 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fp.inverse_roots_loop0_loop0
  (roots : alloc.vec.Vec field.Fp) (x : Array field.Fp 8#usize)
  (w : Array field.Fp 8#usize) (l : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (roots1, l1) => field.Fp.inverse_roots_loop0_loop0.body x w roots1 l1)
    (roots, l)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_roots]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fp.inverse_roots_loop0.body
  (values : Slice field.Fp) (whole : Std.Usize)
  (roots : alloc.vec.Vec field.Fp) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec field.Fp) × Std.Usize) ((alloc.vec.Vec
    field.Fp) × Std.Usize))
  := do
  if i < whole
  then
    let f ← Slice.index_usize values i
    let i1 ← i + 1#usize
    let f1 ← Slice.index_usize values i1
    let i2 ← i + 2#usize
    let f2 ← Slice.index_usize values i2
    let i3 ← i + 3#usize
    let f3 ← Slice.index_usize values i3
    let i4 ← i + 4#usize
    let f4 ← Slice.index_usize values i4
    let i5 ← i + 5#usize
    let f5 ← Slice.index_usize values i5
    let i6 ← i + 6#usize
    let f6 ← Slice.index_usize values i6
    let i7 ← i + 7#usize
    let f7 ← Slice.index_usize values i7
    let w ←
      field.half_powers (Array.make 8#usize [ f, f1, f2, f3, f4, f5, f6, f7 ])
    let roots1 ←
      field.Fp.inverse_roots_loop0_loop0 roots
        (Array.make 8#usize [ f, f1, f2, f3, f4, f5, f6, f7 ]) w 0#usize
    let i8 ← i + 8#usize
    ok (cont (roots1, i8))
  else ok (done (roots, i))

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_roots]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fp.inverse_roots_loop0
  (values : Slice field.Fp) (roots : alloc.vec.Vec field.Fp)
  (whole : Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × Std.Usize)
  := do
  loop
    (fun (roots1, i1) => field.Fp.inverse_roots_loop0.body values whole roots1
      i1)
    (roots, i)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_roots]: loop body 2:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Fp.inverse_roots_loop1.body
  (values : Slice field.Fp) (roots : alloc.vec.Vec field.Fp) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec field.Fp) × Std.Usize) (alloc.vec.Vec
    field.Fp))
  := do
  let i1 := Slice.len values
  if i < i1
  then
    let f ← Slice.index_usize values i
    let o ← field.Fp.inverse_root f
    let f1 ← field.or_zero o
    let roots1 ← alloc.vec.Vec.push roots f1
    let i2 ← i + 1#usize
    ok (cont (roots1, i2))
  else ok (done roots)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_roots]: loop 2:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Fp.inverse_roots_loop1
  (values : Slice field.Fp) (roots : alloc.vec.Vec field.Fp) (i : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (roots1, i1) => field.Fp.inverse_roots_loop1.body values roots1 i1)
    (roots, i)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::inverse_roots]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.inverse_roots
  (values : Slice field.Fp) : Result (alloc.vec.Vec field.Fp) := do
  let i := Slice.len values
  let roots := alloc.vec.Vec.with_capacity field.Fp i
  let i1 := Slice.len values
  let i2 ← i1 / 8#usize
  let whole ← i2 * 8#usize
  let (roots1, i3) ← field.Fp.inverse_roots_loop0 values roots whole 0#usize
  field.Fp.inverse_roots_loop1 values roots1 i3

/-- [moulin_majority_full::field::{moulin_majority_full::field::Fp}::residue]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Fp.residue (x : Std.U64) : Result field.Fp := do
  ok x

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::row]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Ext.row_loop.body
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (c : Std.Usize) (twist : F) (iter : core.ops.range.Range Std.Usize)
  (self : field.Ext F D C) (row : Array F D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext F D C) ×
    (Array F D)) (Array F D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some s =>
    let t ←
      if s <= c
      then do
           let i ← c - s
           Array.index_usize self i
      else
        do
        let i ← D + c
        let i1 ← i - s
        let t1 ← Array.index_usize self i1
        ScalarInst.coreopsarithMulInst.mul twist t1
    let a ← Array.update row s t
    ok (cont (iter1, self, a))

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::row]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Ext.row_loop
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (self : field.Ext F D C)
  (c : Std.Usize) (row : Array F D) (twist : F) :
  Result (Array F D)
  := do
  loop
    (fun (iter1, self1, row1) => field.Ext.row_loop.body ScalarInst c twist
      iter1 self1 row1)
    (iter, self, row)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::row]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.row
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (c : Std.Usize) :
  Result (Array F D)
  := do
  let t ← ScalarInst.ZERO
  let row := Array.repeat D t
  let i ← lift (UScalar.hcast .I64 C)
  let twist ← ScalarInst.small i
  field.Ext.row_loop ScalarInst { start := 0#usize, «end» := D } self c row
    twist

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::matrix]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Ext.matrix_loop.body
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (iter : core.ops.range.Range Std.Usize)
  (matrix : Array (Array F D) D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array F D)
    D)) (Array (Array F D) D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrix)
  | some c =>
    let a ← field.Ext.row ScalarInst self c
    let a1 ← Array.update matrix c a
    ok (cont (iter1, a1))

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::matrix]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Ext.matrix_loop
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (self : field.Ext F D C)
  (matrix : Array (Array F D) D) :
  Result (Array (Array F D) D)
  := do
  loop
    (fun (iter1, matrix1) => field.Ext.matrix_loop.body ScalarInst self iter1
      matrix1)
    (iter, matrix)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::matrix]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.matrix
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) :
  Result (Array (Array F D) D)
  := do
  let t ← ScalarInst.ZERO
  let a := Array.repeat D t
  let matrix := Array.repeat D a
  field.Ext.matrix_loop ScalarInst { start := 0#usize, «end» := D } self matrix

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::under]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Ext.under_loop.body
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (matrix : Array (Array F D) D) (iter : core.ops.range.Range Std.Usize)
  (self : field.Ext F D C) (product : Array F D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext F D C) ×
    (Array F D)) (Array F D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some c =>
    let a ← Array.index_usize matrix c
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice self)
    let t ← ScalarInst.dot s s1
    let a1 ← Array.update product c t
    ok (cont (iter1, self, a1))

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::under]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Ext.under_loop
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (self : field.Ext F D C)
  (matrix : Array (Array F D) D) (product : Array F D) :
  Result (Array F D)
  := do
  loop
    (fun (iter1, self1, product1) => field.Ext.under_loop.body ScalarInst
      matrix iter1 self1 product1)
    (iter, self, product)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::under]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.under
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (matrix : Array (Array F D) D) :
  Result (field.Ext F D C)
  := do
  let t ← ScalarInst.ZERO
  let product := Array.repeat D t
  let product1 ←
    field.Ext.under_loop ScalarInst { start := 0#usize, «end» := D } self
      matrix product
  ok product1

/-- [moulin_majority_full::field::{impl core::ops::arith::Mul<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::mul]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithMulExtExt.mul
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (o : field.Ext F D C) :
  Result (field.Ext F D C)
  := do
  let a ← field.Ext.matrix ScalarInst self
  field.Ext.under ScalarInst o a

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::of]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.of
  {F : Type} (D : Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F)
  (x : F) :
  Result (field.Ext F D C)
  := do
  let t ← ScalarInst.ZERO
  let values := Array.repeat D t
  let values1 ← Array.update values 0#usize x
  ok values1

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Element<F> for moulin_majority_full::field::Ext<F, D, C>}::DEGREE]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority_full.field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE {F : Type} (D :
  Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F) : Std.Usize :=
  D

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Element<F> for moulin_majority_full::field::Ext<F, D, C>}::values]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.Moulin_majority_fullFieldElement.values
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) :
  Result (Slice F)
  := do
  ok (Array.to_slice self)

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Element<F> for moulin_majority_full::field::Ext<F, D, C>}::value]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.Moulin_majority_fullFieldElement.value
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (c : Std.Usize) :
  Result F
  := do
  Array.index_usize self c

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::at]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.at
  {F : Type} (D : Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F)
  (values : Slice F) (i : Std.Usize) :
  Result (field.Ext F D C)
  := do
  let t ← ScalarInst.ZERO
  let own := Array.repeat D t
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut own)
  let i1 ← D * i
  let i2 ← D * i
  let i3 ← i2 + D
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice F)
      values { start := i1, «end» := i3 }
  let s2 ← core.slice.Slice.copy_from_slice ScalarInst.coremarkerCopyInst s s1
  let own1 := to_slice_mut_back s2
  ok own1

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Element<F> for moulin_majority_full::field::Ext<F, D, C>}::read]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.Moulin_majority_fullFieldElement.read
  {F : Type} (D : Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F)
  (values : Slice F) (i : Std.Usize) :
  Result (field.Ext F D C)
  := do
  field.Ext.at D C ScalarInst values i

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Element<F> for moulin_majority_full::field::Ext<F, D, C>}::one]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.Moulin_majority_fullFieldElement.one
  {F : Type} (D : Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F) :
  Result (field.Ext F D C)
  := do
  let t ← ScalarInst.ONE
  field.Ext.of D C ScalarInst t

/-- [moulin_majority_full::field::{impl moulin_majority_full::field::Element<F> for moulin_majority_full::field::Ext<F, D, C>}::zero]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.Moulin_majority_fullFieldElement.zero
  {F : Type} (D : Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F) :
  Result (field.Ext F D C)
  := do
  let t ← ScalarInst.ZERO
  let a := Array.repeat D t
  ok a

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Mul<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithMulExtExt {F : Type} (D : Std.Usize) (C :
  Std.Usize) (ScalarInst : field.Scalar F) : core.ops.arith.Mul (field.Ext F D
  C) (field.Ext F D C) (field.Ext F D C) := {
  mul := field.Ext.Insts.CoreOpsArithMulExtExt.mul ScalarInst
}

/-- [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::sub]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (o : field.Ext F D C)
  (values : Array F D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext F D C) ×
    (Array F D)) (Array F D))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done values)
  | some c =>
    let t ← Array.index_usize values c
    let t1 ← Array.index_usize o c
    let t2 ← ScalarInst.coreopsarithSubInst.sub t t1
    let a ← Array.update values c t2
    ok (cont (iter1, o, a))

/-- [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::sub]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithSubExtExt.sub_loop
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (o : field.Ext F D C)
  (values : Array F D) :
  Result (Array F D)
  := do
  loop
    (fun (iter1, o1, values1) =>
      field.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body ScalarInst iter1 o1
      values1)
    (iter, o, values)

/-- [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::sub]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithSubExtExt.sub
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (o : field.Ext F D C) :
  Result (field.Ext F D C)
  := do
  let values ←
    field.Ext.Insts.CoreOpsArithSubExtExt.sub_loop ScalarInst
      { start := 0#usize, «end» := D } o self
  ok values

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Sub<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithSubExtExt {F : Type} (D : Std.Usize) (C :
  Std.Usize) (ScalarInst : field.Scalar F) : core.ops.arith.Sub (field.Ext F D
  C) (field.Ext F D C) (field.Ext F D C) := {
  sub := field.Ext.Insts.CoreOpsArithSubExtExt.sub ScalarInst
}

/-- [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::add]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (o : field.Ext F D C)
  (values : Array F D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (field.Ext F D C) ×
    (Array F D)) (Array F D))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done values)
  | some c =>
    let t ← Array.index_usize values c
    let t1 ← Array.index_usize o c
    let t2 ← ScalarInst.coreopsarithAddInst.add t t1
    let a ← Array.update values c t2
    ok (cont (iter1, o, a))

/-- [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::add]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithAddExtExt.add_loop
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (o : field.Ext F D C)
  (values : Array F D) :
  Result (Array F D)
  := do
  loop
    (fun (iter1, o1, values1) =>
      field.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body ScalarInst iter1 o1
      values1)
    (iter, o, values)

/-- [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::add]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithAddExtExt.add
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (o : field.Ext F D C) :
  Result (field.Ext F D C)
  := do
  let values ←
    field.Ext.Insts.CoreOpsArithAddExtExt.add_loop ScalarInst
      { start := 0#usize, «end» := D } o self
  ok values

/-- Trait implementation: [moulin_majority_full::field::{impl core::ops::arith::Add<moulin_majority_full::field::Ext<F, D, C>, moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.CoreOpsArithAddExtExt {F : Type} (D : Std.Usize) (C :
  Std.Usize) (ScalarInst : field.Scalar F) : core.ops.arith.Add (field.Ext F D
  C) (field.Ext F D C) (field.Ext F D C) := {
  add := field.Ext.Insts.CoreOpsArithAddExtExt.add ScalarInst
}

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::zero]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.zero
  {F : Type} (D : Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F) :
  Result (field.Ext F D C)
  := do
  let t ← ScalarInst.ZERO
  let a := Array.repeat D t
  ok a

/-- [moulin_majority_full::field::{impl core::default::Default for moulin_majority_full::field::Ext<F, D, C>}::default]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.CoreDefaultDefault.default
  {F : Type} (D : Std.Usize) (C : Std.Usize) (ScalarInst : field.Scalar F) :
  Result (field.Ext F D C)
  := do
  field.Ext.zero D C ScalarInst

/-- Trait implementation: [moulin_majority_full::field::{impl core::default::Default for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.CoreDefaultDefault {F : Type} (D : Std.Usize) (C :
  Std.Usize) (ScalarInst : field.Scalar F) : core.default.Default (field.Ext F
  D C) := {
  default := field.Ext.Insts.CoreDefaultDefault.default D C ScalarInst
}

/-- [moulin_majority_full::field::{impl core::clone::Clone for moulin_majority_full::field::Ext<F, D, C>}::clone]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.CoreCloneClone.clone
  {F : Type} {D : Std.Usize} {C : Std.Usize} (corecloneCloneInst :
  core.clone.Clone F) (self : field.Ext F D C) :
  Result (field.Ext F D C)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [moulin_majority_full::field::{impl core::clone::Clone for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.CoreCloneClone {F : Type} (D : Std.Usize) (C : Std.Usize)
  (corecloneCloneInst : core.clone.Clone F) : core.clone.Clone (field.Ext F D
  C) := {
  clone := field.Ext.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [moulin_majority_full::field::{impl core::marker::Copy for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.CoreMarkerCopy {F : Type} (D : Std.Usize) (C : Std.Usize)
  (coremarkerCopyInst : core.marker.Copy F) : core.marker.Copy (field.Ext F D
  C) := {
  cloneInst := field.Ext.Insts.CoreCloneClone D C coremarkerCopyInst.cloneInst
}

/-- Trait implementation: [moulin_majority_full::field::{impl zeroize::DefaultIsZeroes for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.ZeroizeDefaultIsZeroes {F : Type} (D : Std.Usize) (C :
  Std.Usize) (ScalarInst : field.Scalar F) : zeroize.DefaultIsZeroes (field.Ext
  F D C) := {
  coremarkerCopyInst := field.Ext.Insts.CoreMarkerCopy D C
    ScalarInst.coremarkerCopyInst
  coredefaultDefaultInst := field.Ext.Insts.CoreDefaultDefault D C ScalarInst
}

/-- [moulin_majority_full::field::{impl core::cmp::PartialEq<moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}::eq]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.Insts.CoreCmpPartialEqExt.eq
  {F : Type} {D : Std.Usize} {C : Std.Usize} (corecmpPartialEqInst :
  core.cmp.PartialEq F F) (self : field.Ext F D C) (other : field.Ext F D C) :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq corecmpPartialEqInst self other

/-- Trait implementation: [moulin_majority_full::field::{impl core::cmp::PartialEq<moulin_majority_full::field::Ext<F, D, C>> for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
impl_def field.Ext.Insts.CoreCmpPartialEqExt {F : Type} (D : Std.Usize) (C :
  Std.Usize) (corecmpPartialEqInst : core.cmp.PartialEq F F) :
  core.cmp.PartialEq (field.Ext F D C) (field.Ext F D C) := {
  eq := field.Ext.Insts.CoreCmpPartialEqExt.eq corecmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default
    (field.Ext.Insts.CoreCmpPartialEqExt D C corecmpPartialEqInst)
}

/-- Trait implementation: [moulin_majority_full::field::{impl moulin_majority_full::field::Element<F> for moulin_majority_full::field::Ext<F, D, C>}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Ext.Insts.Moulin_majority_fullFieldElement {F : Type} (D : Std.Usize)
  (C : Std.Usize) (ScalarInst : field.Scalar F) : field.Element (field.Ext F D
  C) F := {
  DEGREE := ok (field.Ext.Insts.Moulin_majority_fullFieldElement.DEGREE D C
    ScalarInst)
  coremarkerCopyInst := field.Ext.Insts.CoreMarkerCopy D C
    ScalarInst.coremarkerCopyInst
  corecmpPartialEqInst := field.Ext.Insts.CoreCmpPartialEqExt D C
    ScalarInst.corecmpPartialEqInst
  coreopsarithAddInst := field.Ext.Insts.CoreOpsArithAddExtExt D C ScalarInst
  coreopsarithSubInst := field.Ext.Insts.CoreOpsArithSubExtExt D C ScalarInst
  coreopsarithMulInst := field.Ext.Insts.CoreOpsArithMulExtExt D C ScalarInst
  zeroizeDefaultIsZeroesInst := field.Ext.Insts.ZeroizeDefaultIsZeroes D C
    ScalarInst
  zero := field.Ext.Insts.Moulin_majority_fullFieldElement.zero D C ScalarInst
  one := field.Ext.Insts.Moulin_majority_fullFieldElement.one D C ScalarInst
  read := field.Ext.Insts.Moulin_majority_fullFieldElement.read D C ScalarInst
  value := field.Ext.Insts.Moulin_majority_fullFieldElement.value ScalarInst
  values := field.Ext.Insts.Moulin_majority_fullFieldElement.values ScalarInst
}

/-- [moulin_majority_full::field::BLOCK]
    Source: 'moulin/majority-full/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.field.BLOCK : Std.Usize := 256#usize

/-- [moulin_majority_full::field::dots_of]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.dots_of_loop.body
  {F : Type} (ScalarInst : field.Scalar F) (rows : Slice F) (block : Slice F)
  (degree : Std.Usize) (dots : secret.Secret (alloc.vec.Vec F)) (c : Std.Usize)
  :
  Result (ControlFlow ((secret.Secret (alloc.vec.Vec F)) × Std.Usize)
    (secret.Secret (alloc.vec.Vec F)))
  := do
  if c < degree
  then
    let i ← c * field.BLOCK
    let i1 ← c * field.BLOCK
    let i2 ← i1 + field.BLOCK
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        F) rows { start := i, «end» := i2 }
    let t ← ScalarInst.dot s block
    let dots1 ←
      secret.SecretVec.push ScalarInst.zeroizeDefaultIsZeroesInst dots t
    let c1 ← c + 1#usize
    ok (cont (dots1, c1))
  else ok (done dots)

/-- [moulin_majority_full::field::dots_of]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.dots_of_loop
  {F : Type} (ScalarInst : field.Scalar F) (rows : Slice F) (block : Slice F)
  (degree : Std.Usize) (dots : secret.Secret (alloc.vec.Vec F)) (c : Std.Usize)
  :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (dots1, c1) => field.dots_of_loop.body ScalarInst rows block degree
      dots1 c1)
    (dots, c)

/-- [moulin_majority_full::field::dots_of]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.dots_of
  {F : Type} (ScalarInst : field.Scalar F) (rows : Slice F) (block : Slice F)
  (degree : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let v := alloc.vec.Vec.with_capacity F degree
  let dots ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
      ScalarInst.zeroizeDefaultIsZeroesInst) v
  field.dots_of_loop ScalarInst rows block degree dots 0#usize

/-- [moulin_majority_full::field::weigh_blocks]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.weigh_blocks_loop.body
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (powers : Slice W) (rows : Slice F) (vector : Slice F)
  (sum : W) (before : W) (start : Std.Usize) :
  Result (ControlFlow (W × W × Std.Usize) (W × W))
  := do
  let i := Slice.len vector
  if start < i
  then
    let i1 := Slice.len vector
    let i2 ← i1 - start
    let «end» ←
      if i2 > field.BLOCK
      then start + field.BLOCK
      else ok (Slice.len vector)
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        F) vector { start, «end» }
    let i3 ← ElementInst.DEGREE
    let dots ← field.dots_of ScalarInst rows s i3
    let v ←
      secret.Secret.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
        ScalarInst.zeroizeDefaultIsZeroesInst) dots
    let s1 := alloc.vec.Vec.deref v
    let t ← ElementInst.read s1 0#usize
    let t1 ← ElementInst.coreopsarithMulInst.mul before t
    let sum1 ← ElementInst.coreopsarithAddInst.add sum t1
    let i4 ← «end» - start
    let i5 ← i4 - 1#usize
    let t2 ← Slice.index_usize powers i5
    let before1 ← ElementInst.coreopsarithMulInst.mul before t2
    ok (cont (sum1, before1, «end»))
  else ok (done (sum, before))

/-- [moulin_majority_full::field::weigh_blocks]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.weigh_blocks_loop
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (powers : Slice W) (rows : Slice F) (vector : Slice F)
  (sum : W) (before : W) (start : Std.Usize) :
  Result (W × W)
  := do
  loop
    (fun (sum1, before1, start1) => field.weigh_blocks_loop.body ScalarInst
      ElementInst powers rows vector sum1 before1 start1)
    (sum, before, start)

/-- [moulin_majority_full::field::weigh_blocks]:
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.weigh_blocks
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (powers : Slice W) (rows : Slice F) (vector : Slice F)
  (sum : W) (before : W) :
  Result (W × W)
  := do
  field.weigh_blocks_loop ScalarInst ElementInst powers rows vector sum before
    0#usize

/-- [moulin_majority_full::field::rows_of]: loop body 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.rows_of_loop0_loop0.body
  {F : Type} {W : Type} (ElementInst : field.Element W F) (powers : Slice W)
  (c : Std.Usize) (rows : alloc.vec.Vec F) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec F) × Std.Usize) (alloc.vec.Vec F))
  := do
  if k < field.BLOCK
  then
    let t ← Slice.index_usize powers k
    let t1 ← ElementInst.value t c
    let rows1 ← alloc.vec.Vec.push rows t1
    let k1 ← k + 1#usize
    ok (cont (rows1, k1))
  else ok (done rows)

/-- [moulin_majority_full::field::rows_of]: loop 1:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.rows_of_loop0_loop0
  {F : Type} {W : Type} (ElementInst : field.Element W F) (powers : Slice W)
  (rows : alloc.vec.Vec F) (c : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (rows1, k1) => field.rows_of_loop0_loop0.body ElementInst powers c
      rows1 k1)
    (rows, k)

/-- [moulin_majority_full::field::rows_of]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.rows_of_loop0.body
  {F : Type} {W : Type} (ElementInst : field.Element W F) (powers : Slice W)
  (rows : alloc.vec.Vec F) (c : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec F) × Std.Usize) (alloc.vec.Vec F))
  := do
  let i ← ElementInst.DEGREE
  if c < i
  then
    let rows1 ← field.rows_of_loop0_loop0 ElementInst powers rows c 0#usize
    let c1 ← c + 1#usize
    ok (cont (rows1, c1))
  else ok (done rows)

/-- [moulin_majority_full::field::rows_of]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.rows_of_loop0
  {F : Type} {W : Type} (ElementInst : field.Element W F) (powers : Slice W)
  (rows : alloc.vec.Vec F) (c : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (rows1, c1) => field.rows_of_loop0.body ElementInst powers rows1 c1)
    (rows, c)

/-- [moulin_majority_full::field::rows_of]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.rows_of
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (powers : Slice W) :
  Result (alloc.vec.Vec F)
  := do
  let i ← ElementInst.DEGREE
  let i1 ← i * field.BLOCK
  let rows := alloc.vec.Vec.with_capacity F i1
  field.rows_of_loop0 ElementInst powers rows 0#usize

/-- [moulin_majority_full::field::powers_of]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.powers_of_loop.body
  {W : Type} (coreopsarithMulInst : core.ops.arith.Mul W W W) (r : W)
  (powers : alloc.vec.Vec W) (k : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec W) × Std.Usize) (alloc.vec.Vec W))
  := do
  if k < field.BLOCK
  then
    let i ← k - 1#usize
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice W) powers i
    let next ← coreopsarithMulInst.mul t r
    let powers1 ← alloc.vec.Vec.push powers next
    let k1 ← k + 1#usize
    ok (cont (powers1, k1))
  else ok (done powers)

/-- [moulin_majority_full::field::powers_of]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.powers_of_loop
  {W : Type} (coreopsarithMulInst : core.ops.arith.Mul W W W) (r : W)
  (powers : alloc.vec.Vec W) (k : Std.Usize) :
  Result (alloc.vec.Vec W)
  := do
  loop
    (fun (powers1, k1) => field.powers_of_loop.body coreopsarithMulInst r
      powers1 k1)
    (powers, k)

/-- [moulin_majority_full::field::powers_of]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.powers_of
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (coreopsarithMulInst :
  core.ops.arith.Mul W W W) (r : W) :
  Result (alloc.vec.Vec W)
  := do
  let powers := alloc.vec.Vec.with_capacity W field.BLOCK
  let powers1 ← alloc.vec.Vec.push powers r
  field.powers_of_loop coreopsarithMulInst r powers1 1#usize

/-- [moulin_majority_full::field::weigh]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.weigh
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (r : W) (first : Slice F) (last : Slice F) :
  Result W
  := do
  let powers ←
    field.powers_of ElementInst.coremarkerCopyInst
      ElementInst.coreopsarithMulInst r
  let s := alloc.vec.Vec.deref powers
  let rows ← field.rows_of ScalarInst ElementInst s
  let s1 := alloc.vec.Vec.deref powers
  let s2 := alloc.vec.Vec.deref rows
  let t ← ElementInst.zero
  let t1 ← ElementInst.one
  let (sum, before) ←
    field.weigh_blocks ScalarInst ElementInst s1 s2 first t t1
  let s3 := alloc.vec.Vec.deref powers
  let s4 := alloc.vec.Vec.deref rows
  let (t2, _) ← field.weigh_blocks ScalarInst ElementInst s3 s4 last sum before
  ok t2

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::scale]: loop body 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.field.Ext.scale_loop.body
  {F : Type} {D : Std.Usize} (ScalarInst : field.Scalar F) (x : F)
  (iter : core.ops.range.Range Std.Usize) (values : Array F D) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array F D)) (Array F
    D))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some c =>
    let t ← Array.index_usize values c
    let t1 ← ScalarInst.coreopsarithMulInst.mul t x
    let a ← Array.update values c t1
    ok (cont (iter1, a))

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::scale]: loop 0:
    Source: 'moulin/majority-full/src/field.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.field.Ext.scale_loop
  {F : Type} {D : Std.Usize} (ScalarInst : field.Scalar F)
  (iter : core.ops.range.Range Std.Usize) (x : F) (values : Array F D) :
  Result (Array F D)
  := do
  loop
    (fun (iter1, values1) => field.Ext.scale_loop.body ScalarInst x iter1
      values1)
    (iter, values)

/-- [moulin_majority_full::field::{moulin_majority_full::field::Ext<F, D, C>}::scale]:
    Source: 'moulin/majority-full/src/field.rs' -/
def _root_.moulin_majority_full.field.Ext.scale
  {F : Type} {D : Std.Usize} {C : Std.Usize} (ScalarInst : field.Scalar F)
  (self : field.Ext F D C) (x : F) :
  Result (field.Ext F D C)
  := do
  let values ←
    field.Ext.scale_loop ScalarInst { start := 0#usize, «end» := D } x self
  ok values

/-- Trait implementation: [moulin_majority_full::field::{impl moulin_majority_full::field::Extended<moulin_majority_full::field::Ext<moulin_majority_full::field::Fp, 8usize, 7usize>> for moulin_majority_full::field::Fp}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fp.Insts.Moulin_majority_fullFieldExtendedExtFp87 : field.Extended
  field.Fp (field.Ext field.Fp 8#usize 7#usize) := {
  ScalarInst := field.Fp.Insts.Moulin_majority_fullFieldScalar
  ElementInst := field.Ext.Insts.Moulin_majority_fullFieldElement 8#usize
    7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar
}

/-- Trait implementation: [moulin_majority_full::field::{impl moulin_majority_full::field::Extended<moulin_majority_full::field::Ext<moulin_majority_full::field::Fq, 16usize, 5usize>> for moulin_majority_full::field::Fq}]
    Source: 'moulin/majority-full/src/field.rs' -/
@[reducible]
def _root_.moulin_majority_full.field.Fq.Insts.Moulin_majority_fullFieldExtendedExtFq165 : field.Extended
  field.Fq (field.Ext field.Fq 16#usize 5#usize) := {
  ScalarInst := field.Fq.Insts.Moulin_majority_fullFieldScalar
  ElementInst := field.Ext.Insts.Moulin_majority_fullFieldElement 16#usize
    5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar
}

end moulin_majority_full
