-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::ring::int192::{impl core::default::Default for moulin_mpc::ring::int192::I192}::default]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.Insts.CoreDefaultDefault.default
  : Result ring.int192.I192 := do
  let a ← core.default.DefaultArray.default 3#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [moulin_mpc::ring::int192::{impl core::default::Default for moulin_mpc::ring::int192::I192}]
    Source: 'moulin/mpc/src/ring/int192.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.int192.I192.Insts.CoreDefaultDefault : core.default.Default
  ring.int192.I192 := {
  default := ring.int192.I192.Insts.CoreDefaultDefault.default
}

/-- [moulin_mpc::ring::int192::{impl core::clone::Clone for moulin_mpc::ring::int192::I192}::clone]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.Insts.CoreCloneClone.clone
  (self : ring.int192.I192) : Result ring.int192.I192 := do
  ok self

/-- Trait implementation: [moulin_mpc::ring::int192::{impl core::clone::Clone for moulin_mpc::ring::int192::I192}]
    Source: 'moulin/mpc/src/ring/int192.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.int192.I192.Insts.CoreCloneClone : core.clone.Clone ring.int192.I192
  := {
  clone := ring.int192.I192.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::ring::int192::{impl core::marker::Copy for moulin_mpc::ring::int192::I192}]
    Source: 'moulin/mpc/src/ring/int192.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.int192.I192.Insts.CoreMarkerCopy : core.marker.Copy ring.int192.I192
  := {
  cloneInst := ring.int192.I192.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::ring::int192::{impl zeroize::DefaultIsZeroes for moulin_mpc::ring::int192::I192}]
    Source: 'moulin/mpc/src/ring/int192.rs' -/
@[reducible]
def _root_.moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  ring.int192.I192 := {
  coremarkerCopyInst := ring.int192.I192.Insts.CoreMarkerCopy
  coredefaultDefaultInst := ring.int192.I192.Insts.CoreDefaultDefault
}

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::bits]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.bits (self : ring.int192.I192) : Result Std.U32 := do
  let i ← Array.index_usize self 2#usize
  if i != 0#u64
  then
    let i1 ← 128#u32 + 64#u32
    let i2 ← Array.index_usize self 2#usize
    let i3 ← lift (core.num.U64.leading_zeros i2)
    i1 - i3
  else
    let i1 ← Array.index_usize self 1#usize
    if i1 != 0#u64
    then
      let i2 ← 64#u32 + 64#u32
      let i3 ← Array.index_usize self 1#usize
      let i4 ← lift (core.num.U64.leading_zeros i3)
      i2 - i4
    else
      let i2 ← Array.index_usize self 0#usize
      let i3 ← lift (core.num.U64.leading_zeros i2)
      64#u32 - i3

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::shr]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.shr
  (self : ring.int192.I192) (k : Std.U32) : Result ring.int192.I192 := do
  let a ← Array.index_usize self 0#usize
  let b ← Array.index_usize self 1#usize
  let c ← Array.index_usize self 2#usize
  let i ← lift (UScalar.hcast .I64 c)
  let i1 ← i >>> 63#i32
  let sign ← lift (IScalar.hcast .U64 i1)
  let words ← k / 64#u32
  let bits ← k % 64#u32
  let moved ←
    match words with
    | 0#uscalar => ok (Array.make 3#usize [ a, b, c ] : Array Std.U64 3#usize)
    | 1#uscalar =>
      ok (Array.make 3#usize [ b, c, sign ] : Array Std.U64 3#usize)
    | _ => ok (Array.make 3#usize [ c, sign, sign ] : Array Std.U64 3#usize)
  if bits = 0#u32
  then ok moved
  else
    let i2 ← Array.index_usize moved 2#usize
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← i3 >>> bits
    let top ← lift (IScalar.hcast .U64 i4)
    let i5 ← Array.index_usize moved 0#usize
    let i6 ← i5 >>> bits
    let i7 ← Array.index_usize moved 1#usize
    let i8 ← 64#u32 - bits
    let i9 ← i7 <<< i8
    let i10 ← lift (i6 ||| i9)
    let i11 ← Array.index_usize moved 1#usize
    let i12 ← i11 >>> bits
    let i13 ← Array.index_usize moved 2#usize
    let i14 ← 64#u32 - bits
    let i15 ← i13 <<< i14
    let i16 ← lift (i12 ||| i15)
    ok (Array.make 3#usize [ i10, i16, top ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::mul_u64]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.mul_u64
  (self : ring.int192.I192) (k : Std.U64) : Result ring.int192.I192 := do
  let i ← Array.index_usize self 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← lift (UScalar.cast .U128 k)
  let a ← i1 * i2
  let i3 ← Array.index_usize self 1#usize
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← lift (UScalar.cast .U128 k)
  let i6 ← i4 * i5
  let i7 ← a >>> 64#i32
  let b ← lift (core.num.U128.wrapping_add i6 i7)
  let i8 ← Array.index_usize self 2#usize
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← lift (UScalar.cast .U128 k)
  let i11 ← lift (core.num.U128.wrapping_mul i9 i10)
  let i12 ← b >>> 64#i32
  let c ← lift (core.num.U128.wrapping_add i11 i12)
  let i13 ← lift (UScalar.cast .U64 a)
  let i14 ← lift (UScalar.cast .U64 b)
  let i15 ← lift (UScalar.cast .U64 c)
  ok (Array.make 3#usize [ i13, i14, i15 ])

/-- [moulin_mpc::ring::int192::carried]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.carried
  (a : Std.U64) (b : Std.U64) (carry : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let i2 ← lift (core.num.U128.wrapping_add i i1)
  let i3 ← lift (UScalar.cast .U128 carry)
  let sum ← lift (core.num.U128.wrapping_add i2 i3)
  let i4 ← lift (UScalar.cast .U64 sum)
  let i5 ← sum >>> 64#i32
  let i6 ← lift (UScalar.cast .U64 i5)
  ok (i4, i6)

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::sub]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.sub
  (self : ring.int192.I192) (other : ring.int192.I192) :
  Result ring.int192.I192
  := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize other 0#usize
  let i2 ← lift (~~~ i1)
  let (a, c) ← ring.int192.carried i i2 1#u64
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize other 1#usize
  let i5 ← lift (~~~ i4)
  let (b, c1) ← ring.int192.carried i3 i5 c
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize other 2#usize
  let i8 ← lift (~~~ i7)
  let (d, _) ← ring.int192.carried i6 i8 c1
  ok (Array.make 3#usize [ a, b, d ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::ONE]
    Source: 'moulin/mpc/src/ring/int192.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.int192.I192.ONE : ring.int192.I192 :=
  Array.make 3#usize [ 1#u64, 0#u64, 0#u64 ]

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::add]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.add
  (self : ring.int192.I192) (other : ring.int192.I192) :
  Result ring.int192.I192
  := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize other 0#usize
  let (a, c) ← ring.int192.carried i i1 0#u64
  let i2 ← Array.index_usize self 1#usize
  let i3 ← Array.index_usize other 1#usize
  let (b, c1) ← ring.int192.carried i2 i3 c
  let i4 ← Array.index_usize self 2#usize
  let i5 ← Array.index_usize other 2#usize
  let (d, _) ← ring.int192.carried i4 i5 c1
  ok (Array.make 3#usize [ a, b, d ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::ZERO]
    Source: 'moulin/mpc/src/ring/int192.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.ring.int192.I192.ZERO : ring.int192.I192 :=
  let a := Array.repeat 3#usize 0#u64
  a

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::low_i64]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.low_i64 (self : ring.int192.I192) : Result Std.I64 := do
  let i ← Array.index_usize self 0#usize
  ok (UScalar.hcast .I64 i)

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::sign]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.sign (self : ring.int192.I192) : Result Std.U64 := do
  let i ← Array.index_usize self 2#usize
  let i1 ← lift (UScalar.hcast .I64 i)
  let i2 ← i1 >>> 63#i32
  ok (IScalar.hcast .U64 i2)

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::above]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.above
  (self : ring.int192.I192) (bound : ring.int192.I192) : Result Std.U64 := do
  let i ← ring.int192.I192.sub bound self
  let i1 ← ring.int192.I192.sign i
  let i2 ← ring.int192.I192.add bound self
  let i3 ← ring.int192.I192.sign i2
  ok (i1 ||| i3)

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::from_i64]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.from_i64 (x : Std.I64) : Result ring.int192.I192 := do
  let i ← x >>> 63#i32
  let sign ← lift (IScalar.hcast .U64 i)
  let i1 ← lift (IScalar.hcast .U64 x)
  ok (Array.make 3#usize [ i1, sign, sign ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::pow2]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.pow2 (k : Std.U32) : Result ring.int192.I192 := do
  massert (k < 191#u32)
  let words := Array.repeat 3#usize 0#u64
  let i ← k % 64#u32
  let i1 ← k / 64#u32
  let i2 ← lift (UScalar.cast .Usize i1)
  let i3 ← 1#u64 <<< i
  let words1 ← Array.update words i2 i3
  ok words1

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::less]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.less
  (self : ring.int192.I192) (other : ring.int192.I192) : Result Std.U64 := do
  let i ← ring.int192.I192.sub self other
  ring.int192.I192.sign i

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::negate]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.negate
  (self : ring.int192.I192) : Result ring.int192.I192 := do
  ring.int192.I192.sub ring.int192.I192.ZERO self

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::select]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.select
  (mask : Std.U64) (a : ring.int192.I192) (b : ring.int192.I192) :
  Result ring.int192.I192
  := do
  let mask1 ← core.hint.black_box mask
  let i ← Array.index_usize b 0#usize
  let i1 ← Array.index_usize a 0#usize
  let i2 ← Array.index_usize b 0#usize
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← lift (mask1 &&& i3)
  let i5 ← lift (i ^^^ i4)
  let i6 ← Array.index_usize b 1#usize
  let i7 ← Array.index_usize a 1#usize
  let i8 ← Array.index_usize b 1#usize
  let i9 ← lift (i7 ^^^ i8)
  let i10 ← lift (mask1 &&& i9)
  let i11 ← lift (i6 ^^^ i10)
  let i12 ← Array.index_usize b 2#usize
  let i13 ← Array.index_usize a 2#usize
  let i14 ← Array.index_usize b 2#usize
  let i15 ← lift (i13 ^^^ i14)
  let i16 ← lift (mask1 &&& i15)
  let i17 ← lift (i12 ^^^ i16)
  ok (Array.make 3#usize [ i5, i11, i17 ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::shl]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.shl
  (self : ring.int192.I192) (k : Std.U32) : Result ring.int192.I192 := do
  let a ← Array.index_usize self 0#usize
  let b ← Array.index_usize self 1#usize
  let c ← Array.index_usize self 2#usize
  let words ← k / 64#u32
  let bits ← k % 64#u32
  let moved ←
    match words with
    | 0#uscalar => ok (Array.make 3#usize [ a, b, c ] : Array Std.U64 3#usize)
    | 1#uscalar =>
      ok (Array.make 3#usize [ 0#u64, a, b ] : Array Std.U64 3#usize)
    | _ => ok (Array.make 3#usize [ 0#u64, 0#u64, a ] : Array Std.U64 3#usize)
  if bits = 0#u32
  then ok moved
  else
    let i ← Array.index_usize moved 0#usize
    let i1 ← i <<< bits
    let i2 ← Array.index_usize moved 1#usize
    let i3 ← i2 <<< bits
    let i4 ← Array.index_usize moved 0#usize
    let i5 ← 64#u32 - bits
    let i6 ← i4 >>> i5
    let i7 ← lift (i3 ||| i6)
    let i8 ← Array.index_usize moved 2#usize
    let i9 ← i8 <<< bits
    let i10 ← Array.index_usize moved 1#usize
    let i11 ← 64#u32 - bits
    let i12 ← i10 >>> i11
    let i13 ← lift (i9 ||| i12)
    ok (Array.make 3#usize [ i1, i7, i13 ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::mul_i64]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.mul_i64
  (self : ring.int192.I192) (k : Std.I64) : Result ring.int192.I192 := do
  let i ← lift (IScalar.hcast .U64 k)
  let whole ← ring.int192.I192.mul_u64 self i
  let i1 ← k >>> 63#i32
  let i2 ← lift (IScalar.hcast .U64 i1)
  let mask ← core.hint.black_box i2
  let i3 ← Array.index_usize self 0#usize
  let i4 ← lift (i3 &&& mask)
  let i5 ← Array.index_usize self 1#usize
  let i6 ← lift (i5 &&& mask)
  ring.int192.I192.sub whole (Array.make 3#usize [ 0#u64, i4, i6 ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::low_i128]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.low_i128 (self : ring.int192.I192) : Result Std.I128 := do
  let i ← Array.index_usize self 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize self 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 64#i32
  let i5 ← lift (i1 ||| i4)
  ok (UScalar.hcast .I128 i5)

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::rounded]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.rounded
  (self : ring.int192.I192) (k : Std.U32) : Result ring.int192.I192 := do
  let i ← k - 1#u32
  let i1 ← ring.int192.I192.pow2 i
  let i2 ← ring.int192.I192.add self i1
  ring.int192.I192.shr i2 k

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::mul_i128]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.mul_i128
  (self : ring.int192.I192) (k : Std.I128) : Result ring.int192.I192 := do
  let i ← lift (IScalar.hcast .U64 k)
  let low ← ring.int192.I192.mul_u64 self i
  let i1 ← k >>> 64#i32
  let i2 ← lift (IScalar.cast .I64 i1)
  let high ← ring.int192.I192.mul_i64 self i2
  let i3 ← Array.index_usize high 0#usize
  let i4 ← Array.index_usize high 1#usize
  ring.int192.I192.add low (Array.make 3#usize [ 0#u64, i3, i4 ])

/-- [moulin_mpc::ring::int192::{moulin_mpc::ring::int192::I192}::from_i128]:
    Source: 'moulin/mpc/src/ring/int192.rs' -/
def _root_.moulin_mpc.ring.int192.I192.from_i128 (x : Std.I128) : Result ring.int192.I192 := do
  let i ← lift (IScalar.hcast .U64 x)
  let i1 ← x >>> 64#i32
  let i2 ← lift (IScalar.hcast .U64 i1)
  let i3 ← x >>> 127#i32
  let i4 ← lift (IScalar.hcast .U64 i3)
  ok (Array.make 3#usize [ i, i2, i4 ])

end moulin_mpc
