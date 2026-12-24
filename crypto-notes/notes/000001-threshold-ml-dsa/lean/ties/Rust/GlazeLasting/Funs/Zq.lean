-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLasting.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLasting.Ext
import Rust.GlazeLasting.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::zq::FOLD]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.zq.FOLD : Std.U64 := 10239#u64

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::ZERO]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.Zq.ZERO : zq.Zq := let a := Array.repeat 3#usize 0#u64
                                               a

/-- [glaze_lasting::zq::{impl core::clone::Clone for glaze_lasting::zq::Zq}::clone]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreCloneClone.clone (self : zq.Zq) : Result zq.Zq := do
  ok self

/-- Trait implementation: [glaze_lasting::zq::{impl core::clone::Clone for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreCloneClone : core.clone.Clone zq.Zq := {
  clone := zq.Zq.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::zq::{impl core::marker::Copy for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreMarkerCopy : core.marker.Copy zq.Zq := {
  cloneInst := zq.Zq.Insts.CoreCloneClone
}

/-- [glaze_lasting::zq::LIMB]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.zq.LIMB : Std.U32 := 44#u32

/-- [glaze_lasting::zq::LOW]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.LOW : Result Std.U64 := do let i ← 1#u64 <<< zq.LIMB
                                                       i - 1#u64

/-- [glaze_lasting::zq::settle]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.settle (x : Array Std.U64 3#usize) : Result zq.Zq := do
  let i ← Array.index_usize x 0#usize
  let a ← lift (core.num.U64.wrapping_add i zq.FOLD)
  let i1 ← Array.index_usize x 1#usize
  let i2 ← a >>> zq.LIMB
  let b ← lift (core.num.U64.wrapping_add i1 i2)
  let i3 ← Array.index_usize x 2#usize
  let i4 ← b >>> zq.LIMB
  let c ← lift (core.num.U64.wrapping_add i3 i4)
  let i5 ← c >>> zq.LIMB
  let i6 ← core.num.U64.wrapping_neg i5
  let «over» ← core.hint.black_box i6
  let i7 ← Array.index_usize x 0#usize
  let i8 ← Array.index_usize x 0#usize
  let i9 ← zq.LOW
  let i10 ← lift (a &&& i9)
  let i11 ← lift (i8 ^^^ i10)
  let i12 ← lift («over» &&& i11)
  let i13 ← lift (i7 ^^^ i12)
  let i14 ← Array.index_usize x 1#usize
  let i15 ← Array.index_usize x 1#usize
  let i16 ← zq.LOW
  let i17 ← lift (b &&& i16)
  let i18 ← lift (i15 ^^^ i17)
  let i19 ← lift («over» &&& i18)
  let i20 ← lift (i14 ^^^ i19)
  let i21 ← Array.index_usize x 2#usize
  let i22 ← Array.index_usize x 2#usize
  let i23 ← zq.LOW
  let i24 ← lift (c &&& i23)
  let i25 ← lift (i22 ^^^ i24)
  let i26 ← lift («over» &&& i25)
  let i27 ← lift (i21 ^^^ i26)
  ok (Array.make 3#usize [ i13, i20, i27 ])

/-- [glaze_lasting::zq::{impl core::ops::arith::Add<glaze_lasting::zq::Zq, glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}::add]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq.add
  (self : zq.Zq) (o : zq.Zq) : Result zq.Zq := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize o 0#usize
  let a ← lift (core.num.U64.wrapping_add i i1)
  let i2 ← Array.index_usize self 1#usize
  let i3 ← Array.index_usize o 1#usize
  let i4 ← lift (core.num.U64.wrapping_add i2 i3)
  let i5 ← a >>> zq.LIMB
  let b ← lift (core.num.U64.wrapping_add i4 i5)
  let i6 ← zq.LOW
  let i7 ← lift (a &&& i6)
  let i8 ← zq.LOW
  let i9 ← lift (b &&& i8)
  let i10 ← Array.index_usize self 2#usize
  let i11 ← Array.index_usize o 2#usize
  let i12 ← lift (core.num.U64.wrapping_add i10 i11)
  let i13 ← b >>> zq.LIMB
  let i14 ← lift (core.num.U64.wrapping_add i12 i13)
  zq.settle (Array.make 3#usize [ i7, i9, i14 ])

/-- [glaze_lasting::zq::{impl core::ops::arith::AddAssign<glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}::add_assign]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign
  (self : zq.Zq) (o : zq.Zq) : Result zq.Zq := do
  zq.Zq.Insts.CoreOpsArithAddZqZq.add self o

/-- [glaze_lasting::zq::BITS]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.zq.BITS : Std.Usize := 132#usize

/-- [glaze_lasting::zq::Q]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.Q : Result moulin_mpc.ring.int192.I192 := do
  let i ← moulin_mpc.ring.int192.I192.pow2 132#u32
  let i1 ← lift (UScalar.hcast .I64 zq.FOLD)
  let i2 ← moulin_mpc.ring.int192.I192.from_i64 i1
  moulin_mpc.ring.int192.I192.sub i i2

/-- [glaze_lasting::zq::{impl core::default::Default for glaze_lasting::zq::Zq}::default]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreDefaultDefault.default : Result zq.Zq := do
  let a ← core.default.DefaultArray.default 3#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [glaze_lasting::zq::{impl core::default::Default for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreDefaultDefault : core.default.Default zq.Zq := {
  default := zq.Zq.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_lasting::zq::{impl zeroize::DefaultIsZeroes for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes zq.Zq := {
  coremarkerCopyInst := zq.Zq.Insts.CoreMarkerCopy
  coredefaultDefaultInst := zq.Zq.Insts.CoreDefaultDefault
}

/-- [glaze_lasting::zq::{impl core::clone::Clone for glaze_lasting::zq::Sum}::clone]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Sum.Insts.CoreCloneClone.clone (self : zq.Sum) : Result zq.Sum := do
  ok self

/-- Trait implementation: [glaze_lasting::zq::{impl core::clone::Clone for glaze_lasting::zq::Sum}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Sum.Insts.CoreCloneClone : core.clone.Clone zq.Sum := {
  clone := zq.Sum.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting::zq::{impl core::marker::Copy for glaze_lasting::zq::Sum}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Sum.Insts.CoreMarkerCopy : core.marker.Copy zq.Sum := {
  cloneInst := zq.Sum.Insts.CoreCloneClone
}

/-- [glaze_lasting::zq::{impl core::default::Default for glaze_lasting::zq::Sum}::default]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Sum.Insts.CoreDefaultDefault.default : Result zq.Sum := do
  let a ← core.default.DefaultArray.default 6#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [glaze_lasting::zq::{impl core::default::Default for glaze_lasting::zq::Sum}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Sum.Insts.CoreDefaultDefault : core.default.Default zq.Sum := {
  default := zq.Sum.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_lasting::zq::{impl zeroize::DefaultIsZeroes for glaze_lasting::zq::Sum}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Sum.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes zq.Sum := {
  coremarkerCopyInst := zq.Sum.Insts.CoreMarkerCopy
  coredefaultDefaultInst := zq.Sum.Insts.CoreDefaultDefault
}

/-- [glaze_lasting::zq::wide]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.wide (a : Std.U64) (b : Std.U64) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  ok (core.num.U128.wrapping_mul i i1)

/-- [glaze_lasting::zq::fold]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.fold (a : Std.U128) (b : Std.U128) (c : Std.U128) : Result zq.Zq := do
  let i ← a >>> zq.LIMB
  let b1 ← lift (core.num.U128.wrapping_add b i)
  let i1 ← b1 >>> zq.LIMB
  let c1 ← lift (core.num.U128.wrapping_add c i1)
  let i2 ← lift (UScalar.cast .U64 a)
  let i3 ← zq.LOW
  let i4 ← lift (i2 &&& i3)
  let i5 ← lift (UScalar.cast .U128 i4)
  let i6 ← c1 >>> zq.LIMB
  let i7 ← lift (UScalar.cast .U128 zq.FOLD)
  let i8 ← lift (core.num.U128.wrapping_mul i6 i7)
  let a1 ← lift (core.num.U128.wrapping_add i5 i8)
  let i9 ← lift (UScalar.cast .U64 b1)
  let i10 ← zq.LOW
  let i11 ← lift (i9 &&& i10)
  let i12 ← lift (UScalar.cast .U128 i11)
  let i13 ← a1 >>> zq.LIMB
  let b2 ← lift (core.num.U128.wrapping_add i12 i13)
  let i14 ← lift (UScalar.cast .U64 c1)
  let i15 ← zq.LOW
  let i16 ← lift (i14 &&& i15)
  let i17 ← b2 >>> zq.LIMB
  let i18 ← lift (UScalar.cast .U64 i17)
  let c2 ← lift (core.num.U64.wrapping_add i16 i18)
  let i19 ← lift (UScalar.cast .U64 a1)
  let i20 ← zq.LOW
  let i21 ← lift (i19 &&& i20)
  let i22 ← c2 >>> zq.LIMB
  let i23 ← lift (core.num.U64.wrapping_mul i22 zq.FOLD)
  let a2 ← lift (core.num.U64.wrapping_add i21 i23)
  let i24 ← lift (UScalar.cast .U64 b2)
  let i25 ← zq.LOW
  let i26 ← lift (i24 &&& i25)
  let i27 ← a2 >>> zq.LIMB
  let b3 ← lift (core.num.U64.wrapping_add i26 i27)
  let i28 ← zq.LOW
  let i29 ← lift (a2 &&& i28)
  let i30 ← zq.LOW
  let i31 ← lift (b3 &&& i30)
  let i32 ← zq.LOW
  let i33 ← lift (c2 &&& i32)
  let i34 ← b3 >>> zq.LIMB
  let i35 ← lift (core.num.U64.wrapping_add i33 i34)
  zq.settle (Array.make 3#usize [ i29, i31, i35 ])

/-- [glaze_lasting::zq::{glaze_lasting::zq::Sum}::ZERO]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.Sum.ZERO : zq.Sum := let a := Array.repeat 6#usize 0#u64
                                                 a

/-- [glaze_lasting::zq::{glaze_lasting::zq::Sum}::add]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Sum.add
  (self : zq.Sum) (i : Std.Usize) (x : Std.U128) : Result zq.Sum := do
  let i1 ← 2#usize * i
  let i2 ← Array.index_usize self i1
  let i3 ← lift (UScalar.cast .U64 x)
  let (low, carry) ← lift (core.num.U64.overflowing_add i2 i3)
  let i4 ← 2#usize * i
  let a ← Array.update self i4 low
  let i5 ← 2#usize * i
  let i6 ← i5 + 1#usize
  let i7 ← Array.index_usize a i6
  let i8 ← x >>> 64#i32
  let i9 ← lift (UScalar.cast .U64 i8)
  let i10 ← lift (core.num.U64.wrapping_add i7 i9)
  let i11 ← lift (UScalar.cast_fromBool .U64 carry)
  let i12 ← lift (core.num.U64.wrapping_add i10 i11)
  let i13 ← 2#usize * i
  let i14 ← i13 + 1#usize
  let a1 ← Array.update a i14 i12
  ok a1

/-- [glaze_lasting::zq::{glaze_lasting::zq::Sum}::add_product]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Sum.add_product
  (self : zq.Sum) (a : zq.Zq) (b : zq.Zq) : Result zq.Sum := do
  let i ← Array.index_usize b 1#usize
  let one ← lift (core.num.U64.wrapping_mul i zq.FOLD)
  let i1 ← Array.index_usize b 2#usize
  let two ← lift (core.num.U64.wrapping_mul i1 zq.FOLD)
  let i2 ← Array.index_usize a 0#usize
  let i3 ← Array.index_usize b 0#usize
  let i4 ← zq.wide i2 i3
  let i5 ← Array.index_usize a 1#usize
  let i6 ← zq.wide i5 two
  let i7 ← lift (core.num.U128.wrapping_add i4 i6)
  let i8 ← Array.index_usize a 2#usize
  let i9 ← zq.wide i8 one
  let i10 ← lift (core.num.U128.wrapping_add i7 i9)
  let self1 ← zq.Sum.add self 0#usize i10
  let i11 ← Array.index_usize a 0#usize
  let i12 ← Array.index_usize b 1#usize
  let i13 ← zq.wide i11 i12
  let i14 ← Array.index_usize a 1#usize
  let i15 ← Array.index_usize b 0#usize
  let i16 ← zq.wide i14 i15
  let i17 ← lift (core.num.U128.wrapping_add i13 i16)
  let i18 ← Array.index_usize a 2#usize
  let i19 ← zq.wide i18 two
  let i20 ← lift (core.num.U128.wrapping_add i17 i19)
  let self2 ← zq.Sum.add self1 1#usize i20
  let i21 ← Array.index_usize a 0#usize
  let i22 ← Array.index_usize b 2#usize
  let i23 ← zq.wide i21 i22
  let i24 ← Array.index_usize a 1#usize
  let i25 ← Array.index_usize b 1#usize
  let i26 ← zq.wide i24 i25
  let i27 ← lift (core.num.U128.wrapping_add i23 i26)
  let i28 ← Array.index_usize a 2#usize
  let i29 ← Array.index_usize b 0#usize
  let i30 ← zq.wide i28 i29
  let i31 ← lift (core.num.U128.wrapping_add i27 i30)
  zq.Sum.add self2 2#usize i31

/-- [glaze_lasting::zq::{glaze_lasting::zq::Sum}::add_small]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.Sum.add_small_loop.body
  (k : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : zq.Sum)
  (a : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Sum × zq.Zq)
    zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← zq.wide i1 k
    let self1 ← zq.Sum.add self i i2
    ok (cont (iter1, self1, a))

/-- [glaze_lasting::zq::{glaze_lasting::zq::Sum}::add_small]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.Sum.add_small_loop
  (iter : core.ops.range.Range Std.Usize) (self : zq.Sum) (a : zq.Zq)
  (k : Std.U64) :
  Result zq.Sum
  := do
  loop
    (fun (iter1, self1, a1) => zq.Sum.add_small_loop.body k iter1 self1 a1)
    (iter, self, a)

/-- [glaze_lasting::zq::{glaze_lasting::zq::Sum}::add_small]:
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Sum.add_small
  (self : zq.Sum) (a : zq.Zq) (k : Std.U64) : Result zq.Sum := do
  zq.Sum.add_small_loop { start := 0#usize, «end» := 3#usize } self a k

/-- [glaze_lasting::zq::{glaze_lasting::zq::Sum}::reduce]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Sum.reduce (self : zq.Sum) : Result zq.Zq := do
  let i ← Array.index_usize self 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize self 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 64#i32
  let i5 ← lift (i1 ||| i4)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← Array.index_usize self 3#usize
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← i9 <<< 64#i32
  let i11 ← lift (i7 ||| i10)
  let i12 ← Array.index_usize self 4#usize
  let i13 ← lift (UScalar.cast .U128 i12)
  let i14 ← Array.index_usize self 5#usize
  let i15 ← lift (UScalar.cast .U128 i14)
  let i16 ← i15 <<< 64#i32
  let i17 ← lift (i13 ||| i16)
  zq.fold i5 i11 i17

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::ONE]
    Source: 'glaze/lasting/src/zq.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.zq.Zq.ONE : zq.Zq := Array.make 3#usize [ 1#u64, 0#u64, 0#u64 ]

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::from_u64]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.from_u64 (x : Std.U64) : Result zq.Zq := do
  let i ← zq.LOW
  let i1 ← lift (x &&& i)
  let i2 ← x >>> zq.LIMB
  ok (Array.make 3#usize [ i1, i2, 0#u64 ])

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::from_words]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.from_words (low : Std.U128) (top : Std.U64) : Result zq.Zq := do
  let i ← lift (UScalar.cast .U64 low)
  let i1 ← zq.LOW
  let i2 ← lift (i &&& i1)
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← low >>> zq.LIMB
  let i5 ← lift (UScalar.cast .U64 i4)
  let i6 ← zq.LOW
  let i7 ← lift (i5 &&& i6)
  let i8 ← lift (UScalar.cast .U128 i7)
  let i9 ← low >>> 88#i32
  let i10 ← lift (UScalar.cast .U128 top)
  let i11 ← i10 <<< 40#i32
  let i12 ← lift (i9 ||| i11)
  zq.fold i3 i8 i12

/-- [glaze_lasting::zq::{impl core::ops::arith::Sub<glaze_lasting::zq::Zq, glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}::sub]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub
  (self : zq.Zq) (o : zq.Zq) : Result zq.Zq := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize o 0#usize
  let a ← lift (core.num.U64.wrapping_sub i i1)
  let i2 ← Array.index_usize self 1#usize
  let i3 ← Array.index_usize o 1#usize
  let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
  let i5 ← a >>> 63#i32
  let b ← lift (core.num.U64.wrapping_sub i4 i5)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize o 2#usize
  let i8 ← lift (core.num.U64.wrapping_sub i6 i7)
  let i9 ← b >>> 63#i32
  let c ← lift (core.num.U64.wrapping_sub i8 i9)
  let i10 ← zq.LOW
  let i11 ← lift (a &&& i10)
  let i12 ← c >>> 63#i32
  let i13 ← core.num.U64.wrapping_neg i12
  let i14 ← core.hint.black_box i13
  let i15 ← lift (zq.FOLD &&& i14)
  let a1 ← lift (core.num.U64.wrapping_sub i11 i15)
  let i16 ← zq.LOW
  let i17 ← lift (b &&& i16)
  let i18 ← a1 >>> 63#i32
  let b1 ← lift (core.num.U64.wrapping_sub i17 i18)
  let i19 ← zq.LOW
  let i20 ← lift (a1 &&& i19)
  let i21 ← zq.LOW
  let i22 ← lift (b1 &&& i21)
  let i23 ← zq.LOW
  let i24 ← lift (c &&& i23)
  let i25 ← b1 >>> 63#i32
  let i26 ← lift (core.num.U64.wrapping_sub i24 i25)
  let i27 ← zq.LOW
  let i28 ← lift (i26 &&& i27)
  ok (Array.make 3#usize [ i20, i22, i28 ])

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::masked]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.masked (self : zq.Zq) (mask : Std.U64) : Result zq.Zq := do
  let i ← Array.index_usize self 0#usize
  let i1 ← lift (i &&& mask)
  let i2 ← Array.index_usize self 1#usize
  let i3 ← lift (i2 &&& mask)
  let i4 ← Array.index_usize self 2#usize
  let i5 ← lift (i4 &&& mask)
  ok (Array.make 3#usize [ i1, i3, i5 ])

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::from_big]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.from_big (x : moulin_mpc.ring.int192.I192) : Result zq.Zq := do
  let i ← Array.index_usize x 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← Array.index_usize x 1#usize
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i3 <<< 64#i32
  let i5 ← lift (i1 ||| i4)
  let i6 ← Array.index_usize x 2#usize
  let words ← zq.Zq.from_words i5 i6
  let i7 ← zq.FOLD <<< 16#i32
  let i8 ← moulin_mpc.ring.int192.I192.sign x
  let i9 ← core.hint.black_box i8
  let z ← zq.Zq.masked (Array.make 3#usize [ 0#u64, i7, 0#u64 ]) i9
  zq.Zq.Insts.CoreOpsArithSubZqZq.sub words z

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::from_i128]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.from_i128 (x : Std.I128) : Result zq.Zq := do
  let i ← moulin_mpc.ring.int192.I192.from_i128 x
  zq.Zq.from_big i

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::from_i64]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.from_i64 (x : Std.I64) : Result zq.Zq := do
  let i ← moulin_mpc.ring.int192.I192.from_i64 x
  zq.Zq.from_big i

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::value]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.value (self : zq.Zq) : Result moulin_mpc.ring.int192.I192 := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize self 1#usize
  let i2 ← i1 <<< 44#i32
  let i3 ← lift (i ||| i2)
  let i4 ← Array.index_usize self 1#usize
  let i5 ← i4 >>> 20#i32
  let i6 ← Array.index_usize self 2#usize
  let i7 ← i6 <<< 24#i32
  let i8 ← lift (i5 ||| i7)
  let i9 ← Array.index_usize self 2#usize
  let i10 ← i9 >>> 40#i32
  ok (Array.make 3#usize [ i3, i8, i10 ])

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::centred]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.centred (self : zq.Zq) : Result moulin_mpc.ring.int192.I192 := do
  let x ← zq.Zq.value self
  let i ← zq.Q
  let i1 ← moulin_mpc.ring.int192.I192.shr i 1#u32
  let i2 ← moulin_mpc.ring.int192.I192.less i1 x
  let i3 ← zq.Q
  let i4 ← moulin_mpc.ring.int192.I192.sub x i3
  moulin_mpc.ring.int192.I192.select i2 i4 x

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::any]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.any (self : zq.Zq) : Result Std.U64 := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize self 1#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize self 2#usize
  ok (i2 ||| i3)

/-- [glaze_lasting::zq::{impl core::ops::arith::Mul<glaze_lasting::zq::Zq, glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}::mul]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul
  (self : zq.Zq) (o : zq.Zq) : Result zq.Zq := do
  let s ← zq.Sum.add_product zq.Sum.ZERO self o
  zq.Sum.reduce s

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::pow]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.Zq.pow_loop.body
  (self : zq.Zq) (e : moulin_mpc.ring.int192.I192) (out : zq.Zq) (i : Std.U32)
  :
  Result (ControlFlow (zq.Zq × Std.U32) zq.Zq)
  := do
  if i > 0#u32
  then
    let i1 ← i - 1#u32
    let out1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul out out
    let i2 ← moulin_mpc.ring.int192.I192.shr e i1
    let i3 ← Array.index_usize i2 0#usize
    let i4 ← lift (i3 &&& 1#u64)
    if i4 = 1#u64
    then
      let out2 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul out1 self
      ok (cont (out2, i1))
    else ok (cont (out1, i1))
  else ok (done out)

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::pow]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.Zq.pow_loop
  (self : zq.Zq) (e : moulin_mpc.ring.int192.I192) (out : zq.Zq) (i : Std.U32)
  :
  Result zq.Zq
  := do
  loop
    (fun (out1, i1) => zq.Zq.pow_loop.body self e out1 i1)
    (out, i)

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::pow]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.pow
  (self : zq.Zq) (e : moulin_mpc.ring.int192.I192) : Result zq.Zq := do
  let i ← moulin_mpc.ring.int192.I192.bits e
  zq.Zq.pow_loop self e zq.Zq.ONE i

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::inverse]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.inverse (self : zq.Zq) : Result zq.Zq := do
  let i ← moulin_mpc.ring.int192.I192.from_i64 2#i64
  let i1 ← zq.Q
  let i2 ← moulin_mpc.ring.int192.I192.sub i1 i
  zq.Zq.pow self i2

/-- [glaze_lasting::zq::above]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.above (x : Array Std.U64 3#usize) : Result Std.U64 := do
  let i ← Array.index_usize x 2#usize
  let i1 ← Array.index_usize x 1#usize
  let i2 ← Array.index_usize x 0#usize
  let i3 ← lift (core.num.U64.wrapping_add i2 zq.FOLD)
  let i4 ← i3 >>> zq.LIMB
  let i5 ← lift (core.num.U64.wrapping_add i1 i4)
  let i6 ← i5 >>> zq.LIMB
  let i7 ← lift (core.num.U64.wrapping_add i i6)
  i7 >>> zq.LIMB

/-- [glaze_lasting::zq::limbs]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.limbs
  (low : Std.U128) (top : Std.U64) : Result (Array Std.U64 3#usize) := do
  let i ← lift (UScalar.cast .U64 low)
  let i1 ← zq.LOW
  let i2 ← lift (i &&& i1)
  let i3 ← low >>> zq.LIMB
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← zq.LOW
  let i6 ← lift (i4 &&& i5)
  let i7 ← low >>> 88#i32
  let i8 ← lift (UScalar.cast .U64 i7)
  let i9 ← top <<< 40#i32
  let i10 ← lift (i8 ||| i9)
  ok (Array.make 3#usize [ i2, i6, i10 ])

/-- [glaze_lasting::zq::word]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.word (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U128 := do
  let x := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut x)
  let i ← «at» + 16#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let x1 := to_slice_mut_back s2
  ok (core.num.U128.from_le_bytes x1)

/-- [glaze_lasting::zq::keep]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.keep_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice zq.Zq) (done1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice zq.Zq) ×
    Std.Usize) (Std.Usize × (Slice zq.Zq)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (done1, out))
  | some i =>
    let i1 ← 17#usize * i
    let i2 ← zq.word b i1
    let i3 ← 17#usize * i
    let i4 ← i3 + 16#usize
    let i5 ← Slice.index_usize b i4
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← lift (i6 &&& 15#u64)
    let x ← zq.limbs i2 i7
    let i8 ← zq.above x
    let i9 ← ct.open core.marker.CopyU64 i8
    if i9 = 0#u64
    then
      let s ← Slice.update out done1 x
      let done2 ← done1 + 1#usize
      ok (cont (iter1, s, done2))
    else ok (cont (iter1, out, done1))

/-- [glaze_lasting::zq::keep]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.keep_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Slice zq.Zq) (done1 : Std.Usize) :
  Result (Std.Usize × (Slice zq.Zq))
  := do
  loop
    (fun (iter1, out1, done2) => zq.keep_loop.body b iter1 out1 done2)
    (iter, out, done1)

/-- [glaze_lasting::zq::keep]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.keep
  (b : Slice Std.U8) (out : Slice zq.Zq) (done1 : Std.Usize) :
  Result (Std.Usize × (Slice zq.Zq))
  := do
  let i := Slice.len b
  let i1 ← i / 17#usize
  zq.keep_loop { start := 0#usize, «end» := i1 } b out done1

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::fill]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.Zq.fill_loop.body
  (s : mldsa.keccak.Stream) (out : Slice zq.Zq) (b : Array Std.U8 136#usize)
  (done1 : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Slice zq.Zq) × (Array Std.U8
    136#usize) × Std.Usize) (mldsa.keccak.Stream × (Slice zq.Zq) × (Array
    Std.U8 136#usize)))
  := do
  let i := Slice.len out
  if done1 < i
  then
    let i1 := Slice.len out
    let i2 ← i1 - done1
    let count ←
      if i2 < 8#usize
      then let i3 := Slice.len out
           i3 - done1
      else ok 8#usize
    let i3 ← 17#usize * count
    let (s1, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b
        { «end» := i3 }
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let b1 := index_mut_back s3
    let i4 ← 17#usize * count
    let s4 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b1
        { «end» := i4 }
    let (done2, out1) ← zq.keep s4 out done1
    ok (cont (s2, out1, b1, done2))
  else ok (done (s, out, b))

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::fill]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.Zq.fill_loop
  (s : mldsa.keccak.Stream) (out : Slice zq.Zq) (b : Array Std.U8 136#usize)
  (done1 : Std.Usize) :
  Result (mldsa.keccak.Stream × (Slice zq.Zq) × (Array Std.U8 136#usize))
  := do
  loop
    (fun (s1, out1, b1, done2) => zq.Zq.fill_loop.body s1 out1 b1 done2)
    (s, out, b, done1)

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::fill]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.fill
  (s : mldsa.keccak.Stream) (out : Slice zq.Zq) :
  Result (mldsa.keccak.Stream × (Slice zq.Zq))
  := do
  let b := Array.repeat 136#usize 0#u8
  let (s1, out1, b1) ← zq.Zq.fill_loop s out b 0#usize
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b1
  ok (s1, out1)

/-- [glaze_lasting::zq::{glaze_lasting::zq::Zq}::draw]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.draw
  (s : mldsa.keccak.Stream) : Result (zq.Zq × mldsa.keccak.Stream) := do
  let (s1, to_slice_mut_back) ←
    lift (Array.to_slice_mut (Array.make 1#usize [ zq.Zq.ZERO ]))
  let (s2, s3) ← zq.Zq.fill s s1
  let out := to_slice_mut_back s3
  let z ← Array.index_usize out 0#usize
  ok (z, s2)

/-- Trait implementation: [glaze_lasting::zq::{impl core::ops::arith::Add<glaze_lasting::zq::Zq, glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithAddZqZq : moulin_core.core.ops.arith.Add zq.Zq zq.Zq zq.Zq := {
  add := zq.Zq.Insts.CoreOpsArithAddZqZq.add
}

/-- Trait implementation: [glaze_lasting::zq::{impl core::ops::arith::Sub<glaze_lasting::zq::Zq, glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq : moulin_core.core.ops.arith.Sub zq.Zq zq.Zq zq.Zq := {
  sub := zq.Zq.Insts.CoreOpsArithSubZqZq.sub
}

/-- [glaze_lasting::zq::{impl core::ops::arith::Neg<glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}::neg]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithNegZq.neg (self : zq.Zq) : Result zq.Zq := do
  zq.Zq.Insts.CoreOpsArithSubZqZq.sub zq.Zq.ZERO self

/-- Trait implementation: [glaze_lasting::zq::{impl core::ops::arith::Neg<glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithNegZq : moulin_core.core.ops.arith.Neg zq.Zq zq.Zq := {
  neg := zq.Zq.Insts.CoreOpsArithNegZq.neg
}

/-- Trait implementation: [glaze_lasting::zq::{impl core::ops::arith::Mul<glaze_lasting::zq::Zq, glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq : moulin_core.core.ops.arith.Mul zq.Zq zq.Zq zq.Zq := {
  mul := zq.Zq.Insts.CoreOpsArithMulZqZq.mul
}

/-- Trait implementation: [glaze_lasting::zq::{impl core::ops::arith::AddAssign<glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithAddAssignZq : glaze_proof.core.ops.arith.AddAssign zq.Zq zq.Zq
  := {
  add_assign := zq.Zq.Insts.CoreOpsArithAddAssignZq.add_assign
}

/-- [glaze_lasting::zq::{impl core::ops::arith::SubAssign<glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}::sub_assign]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign
  (self : zq.Zq) (o : zq.Zq) : Result zq.Zq := do
  zq.Zq.Insts.CoreOpsArithSubZqZq.sub self o

/-- Trait implementation: [glaze_lasting::zq::{impl core::ops::arith::SubAssign<glaze_lasting::zq::Zq> for glaze_lasting::zq::Zq}]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq.Insts.CoreOpsArithSubAssignZq : glaze_proof.core.ops.arith.SubAssign zq.Zq zq.Zq
  := {
  sub_assign := zq.Zq.Insts.CoreOpsArithSubAssignZq.sub_assign
}

/-- [glaze_lasting::zq::bytes]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.bytes (count : Std.Usize) : Result Std.Usize := do
  let i ← zq.BITS * count
  core.num.Usize.div_ceil i 8#usize

/-- [glaze_lasting::zq::pack]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.pack_loop.body
  (values : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 2#usize * i
    let z ← Slice.index_usize values i1
    let i2 ← Array.index_usize z 0#usize
    let i3 ← lift (UScalar.cast .U128 i2)
    let i4 ← Array.index_usize z 1#usize
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← i5 <<< zq.LIMB
    let i7 ← lift (i3 ||| i6)
    let i8 ← Array.index_usize z 2#usize
    let i9 ← lift (UScalar.cast .U128 i8)
    let i10 ← i9 <<< 88#i32
    let i11 ← lift (i7 ||| i10)
    let a ← lift (core.num.U128.to_le_bytes i11)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let i12 ← 2#usize * i
    let i13 ← i12 + 1#usize
    let i14 := Slice.len values
    if i13 < i14
    then
      let i15 ← 2#usize * i
      let i16 ← i15 + 1#usize
      let z1 ← Slice.index_usize values i16
      let i17 ← Array.index_usize z 2#usize
      let i18 ← i17 >>> 40#i32
      let i19 ← Array.index_usize z1 0#usize
      let i20 ← i19 <<< 4#i32
      let i21 ← lift (i18 ||| i20)
      let i22 ← lift (UScalar.cast .U8 i21)
      let out2 ← alloc.vec.Vec.push out1 i22
      let i23 ← Array.index_usize z1 0#usize
      let i24 ← i23 >>> 4#i32
      let i25 ← lift (UScalar.cast .U128 i24)
      let i26 ← Array.index_usize z1 1#usize
      let i27 ← lift (UScalar.cast .U128 i26)
      let i28 ← i27 <<< 40#i32
      let i29 ← lift (i25 ||| i28)
      let i30 ← Array.index_usize z1 2#usize
      let i31 ← lift (UScalar.cast .U128 i30)
      let i32 ← i31 <<< 84#i32
      let i33 ← lift (i29 ||| i32)
      let a1 ← lift (core.num.U128.to_le_bytes i33)
      let s1 ← lift (Array.to_slice a1)
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
      ok (cont (iter1, out3))
    else
      let i15 ← Array.index_usize z 2#usize
      let i16 ← i15 >>> 40#i32
      let i17 ← lift (UScalar.cast .U8 i16)
      let out2 ← alloc.vec.Vec.push out1 i17
      ok (cont (iter1, out2))

/-- [glaze_lasting::zq::pack]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.pack_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice zq.Zq)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => zq.pack_loop.body values iter1 out1)
    (iter, out)

/-- [glaze_lasting::zq::pack]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.pack
  (values : Slice zq.Zq) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let i1 ← zq.bytes i
  let out1 ← alloc.vec.Vec.reserve Global out i1
  let i2 := Slice.len values
  let i3 ← core.num.Usize.div_ceil i2 2#usize
  zq.pack_loop { start := 0#usize, «end» := i3 } values out1

/-- [glaze_lasting::zq::unpack_masked]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.unpack_masked_loop.body
  (b : Slice Std.U8) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec zq.Zq)
  (off : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec zq.Zq)
    × Std.U64) ((alloc.vec.Vec zq.Zq) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, off))
  | some i =>
    let i1 ← 33#usize * i
    let i2 ← i1 + 16#usize
    let i3 ← Slice.index_usize b i2
    let middle ← lift (UScalar.cast .U64 i3)
    let i4 ← 33#usize * i
    let i5 ← zq.word b i4
    let i6 ← lift (middle &&& 15#u64)
    let x ← zq.limbs i5 i6
    let i7 ← zq.above x
    let off1 ← lift (off ||| i7)
    let out1 ← alloc.vec.Vec.push out x
    let i8 ← 2#usize * i
    let i9 ← i8 + 1#usize
    if i9 < count
    then
      let i10 ← 33#usize * i
      let i11 ← i10 + 17#usize
      let high ← zq.word b i11
      let i12 ← high <<< 4#i32
      let i13 ← middle >>> 4#i32
      let i14 ← lift (UScalar.cast .U128 i13)
      let i15 ← lift (i12 ||| i14)
      let i16 ← high >>> 124#i32
      let i17 ← lift (UScalar.cast .U64 i16)
      let y ← zq.limbs i15 i17
      let i18 ← zq.above y
      let off2 ← lift (off1 ||| i18)
      let out2 ← alloc.vec.Vec.push out1 y
      ok (cont (iter1, out2, off2))
    else
      let i10 ← middle >>> 4#i32
      let off2 ← lift (off1 ||| i10)
      ok (cont (iter1, out1, off2))

/-- [glaze_lasting::zq::unpack_masked]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.unpack_masked_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (count : Std.Usize) (out : alloc.vec.Vec zq.Zq) (off : Std.U64) :
  Result ((alloc.vec.Vec zq.Zq) × Std.U64)
  := do
  loop
    (fun (iter1, out1, off1) => zq.unpack_masked_loop.body b count iter1 out1
      off1)
    (iter, out, off)

/-- [glaze_lasting::zq::unpack_masked]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.unpack_masked
  (b : Slice Std.U8) (count : Std.Usize) :
  Result ((alloc.vec.Vec zq.Zq) × Std.U64)
  := do
  let out := alloc.vec.Vec.with_capacity zq.Zq count
  let i ← core.num.Usize.div_ceil count 2#usize
  zq.unpack_masked_loop { start := 0#usize, «end» := i } b count out 0#u64

/-- [glaze_lasting::zq::unpack]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.unpack
  (b : Slice Std.U8) (count : Std.Usize) :
  Result (Option (alloc.vec.Vec zq.Zq))
  := do
  let i := Slice.len b
  let i1 ← zq.bytes count
  if i != i1
  then ok none
  else
    let (out, off) ← zq.unpack_masked b count
    let i2 ← ct.open core.marker.CopyU64 off
    if i2 = 0#u64
    then ok (some out)
    else ok none

/-- [glaze_lasting::zq::dot]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.dot_loop.body
  (a : Slice zq.Zq) (b : Slice zq.Zq) (iter : core.ops.range.Range Std.Usize)
  (s : zq.Sum) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Sum) zq.Sum)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let z ← Slice.index_usize a i
    let z1 ← Slice.index_usize b i
    let s1 ← zq.Sum.add_product s z z1
    ok (cont (iter1, s1))

/-- [glaze_lasting::zq::dot]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice zq.Zq) (b : Slice zq.Zq)
  (s : zq.Sum) :
  Result zq.Sum
  := do
  loop
    (fun (iter1, s1) => zq.dot_loop.body a b iter1 s1)
    (iter, s)

/-- [glaze_lasting::zq::dot]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.dot (a : Slice zq.Zq) (b : Slice zq.Zq) : Result zq.Zq := do
  let i := Slice.len a
  let s ← zq.dot_loop { start := 0#usize, «end» := i } a b zq.Sum.ZERO
  zq.Sum.reduce s

/-- [glaze_lasting::zq::lagrange]: loop body 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.zq.lagrange_loop.body
  (set : Slice Std.Usize) (place : Std.Usize) (x : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (above : zq.Zq) (below : zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × zq.Zq × zq.Zq) (zq.Zq
    × zq.Zq))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (above, below))
  | some i =>
    if i != place
    then
      let i1 ← Slice.index_usize set i
      let i2 ← lift (UScalar.hcast .I64 i1)
      let i3 ← x - i2
      let i4 ← i3 - 1#i64
      let z ← zq.Zq.from_i64 i4
      let above1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul above z
      let i5 ← Slice.index_usize set place
      let i6 ← lift (UScalar.hcast .I64 i5)
      let i7 ← Slice.index_usize set i
      let i8 ← lift (UScalar.hcast .I64 i7)
      let i9 ← i6 - i8
      let z1 ← zq.Zq.from_i64 i9
      let below1 ← zq.Zq.Insts.CoreOpsArithMulZqZq.mul below z1
      ok (cont (iter1, above1, below1))
    else ok (cont (iter1, above, below))

/-- [glaze_lasting::zq::lagrange]: loop 0:
    Source: 'glaze/lasting/src/zq.rs' -/
@[rust_loop]
def _root_.glaze_lasting.zq.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (place : Std.Usize) (x : Std.I64) (above : zq.Zq) (below : zq.Zq) :
  Result (zq.Zq × zq.Zq)
  := do
  loop
    (fun (iter1, above1, below1) => zq.lagrange_loop.body set place x iter1
      above1 below1)
    (iter, above, below)

/-- [glaze_lasting::zq::lagrange]:
    Source: 'glaze/lasting/src/zq.rs' -/
def _root_.glaze_lasting.zq.lagrange
  (set : Slice Std.Usize) (place : Std.Usize) (x : Std.I64) :
  Result zq.Zq
  := do
  let i := Slice.len set
  let (above, below) ←
    zq.lagrange_loop { start := 0#usize, «end» := i } set place x zq.Zq.ONE
      zq.Zq.ONE
  let z ← zq.Zq.inverse below
  zq.Zq.Insts.CoreOpsArithMulZqZq.mul above z

end glaze_lasting
