-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Clmul
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::clmul::imp::{aggregate_verify::clmul::imp::V}::shr]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.shr
  (N : Std.I32) (self : clmul.imp.V) : Result clmul.imp.V := do
  let i ← Array.index_usize self 0#usize
  let i1 ← i >>> N
  let i2 ← Array.index_usize self 1#usize
  let i3 ← i2 >>> N
  ok (Array.make 2#usize [ i1, i3 ])

/-- [aggregate_verify::clmul::imp::{aggregate_verify::clmul::imp::V}::shl]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.shl
  (N : Std.I32) (self : clmul.imp.V) : Result clmul.imp.V := do
  let i ← Array.index_usize self 0#usize
  let i1 ← i <<< N
  let i2 ← Array.index_usize self 1#usize
  let i3 ← i2 <<< N
  ok (Array.make 2#usize [ i1, i3 ])

/-- [aggregate_verify::clmul::imp::{aggregate_verify::clmul::imp::V}::his]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.his
  (self : clmul.imp.V) (o : clmul.imp.V) : Result clmul.imp.V := do
  let i ← Array.index_usize self 1#usize
  let i1 ← Array.index_usize o 1#usize
  ok (Array.make 2#usize [ i, i1 ])

/-- [aggregate_verify::clmul::imp::{aggregate_verify::clmul::imp::V}::los]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.los
  (self : clmul.imp.V) (o : clmul.imp.V) : Result clmul.imp.V := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize o 0#usize
  ok (Array.make 2#usize [ i, i1 ])

/-- [aggregate_verify::clmul::imp::{aggregate_verify::clmul::imp::V}::xor]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.xor
  (self : clmul.imp.V) (o : clmul.imp.V) : Result clmul.imp.V := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize o 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize o 1#usize
  let i5 ← lift (i3 ^^^ i4)
  ok (Array.make 2#usize [ i2, i5 ])

/-- [aggregate_verify::clmul::{aggregate_verify::clmul::imp::V}::reduce]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.V.reduce
  (self : clmul.imp.V) (o : clmul.imp.V) : Result clmul.imp.V := do
  let lo ← clmul.imp.V.los self o
  let hi ← clmul.imp.V.his self o
  let v ← clmul.imp.V.shr 63#i32 hi
  let v1 ← clmul.imp.V.xor hi v
  let v2 ← clmul.imp.V.shr 61#i32 hi
  let v3 ← clmul.imp.V.shr 60#i32 hi
  let v4 ← clmul.imp.V.xor v2 v3
  let h ← clmul.imp.V.xor v1 v4
  let v5 ← clmul.imp.V.xor lo h
  let v6 ← clmul.imp.V.shl 1#i32 h
  let v7 ← clmul.imp.V.xor v5 v6
  let v8 ← clmul.imp.V.shl 3#i32 h
  let v9 ← clmul.imp.V.shl 4#i32 h
  let v10 ← clmul.imp.V.xor v8 v9
  clmul.imp.V.xor v7 v10

/-- [aggregate_verify::clmul::{aggregate_verify::clmul::imp::V}::reduce_one]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.V.reduce_one
  (HW : Bool) (self : clmul.imp.V) : Result clmul.imp.V := do
  clmul.V.reduce self self

/-- [aggregate_verify::clmul::imp::{aggregate_verify::clmul::imp::V}::get]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.get (self : clmul.imp.V) : Result (Array Std.U64 2#usize) := do
  ok self

/-- [aggregate_verify::clmul::imp::{aggregate_verify::clmul::imp::V}::new]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.new (lo : Std.U64) (hi : Std.U64) : Result clmul.imp.V := do
  ok (Array.make 2#usize [ lo, hi ])

/-- [aggregate_verify::clmul::{aggregate_verify::clmul::imp::V}::zero]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.V.zero : Result clmul.imp.V := do
  clmul.imp.V.new 0#u64 0#u64

/-- [aggregate_verify::clmul::{aggregate_verify::clmul::imp::V}::times_x]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.V.times_x (self : clmul.imp.V) : Result clmul.imp.V := do
  let v ← clmul.imp.V.shl 1#i32 self
  let v1 ← clmul.V.zero
  let v2 ← clmul.imp.V.los v1 self
  let v3 ← clmul.imp.V.shr 63#i32 v2
  clmul.imp.V.xor v v3

/-- [aggregate_verify::clmul::hw]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.hw : Result Bool := do
  ok false

/-- [aggregate_verify::clmul::part]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.part (w : Std.U64) (k : Std.U32) : Result Std.U128 := do
  let i ← k % 4#u32
  let i1 ← 1229782938247303441#u64 <<< i
  let i2 ← lift (w &&& i1)
  ok (UScalar.cast .U128 i2)

/-- [aggregate_verify::clmul::quarter]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.quarter
  (a : Std.U64) (b : Std.U64) (r : Std.U32) : Result Std.U128 := do
  let i ← lift (a &&& 15#u64)
  let low ← lift (UScalar.cast .U128 i)
  let i1 ← lift (~~~ 15#u64)
  let high ← lift (a &&& i1)
  let i2 ← clmul.part high 0#u32
  let i3 ← clmul.part b r
  let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
  let i5 ← clmul.part high 2#u32
  let i6 ← r + 2#u32
  let i7 ← clmul.part b i6
  let i8 ← lift (core.num.U128.wrapping_mul i5 i7)
  let even ← lift (i4 ^^^ i8)
  let i9 ← clmul.part high 1#u32
  let i10 ← r + 3#u32
  let i11 ← clmul.part b i10
  let i12 ← lift (core.num.U128.wrapping_mul i9 i11)
  let i13 ← clmul.part high 3#u32
  let i14 ← r + 1#u32
  let i15 ← clmul.part b i14
  let i16 ← lift (core.num.U128.wrapping_mul i13 i15)
  let odd ← lift (i12 ^^^ i16)
  let places ← 22685491128062564230891640495451214097#u128 <<< r
  let i17 ← lift (even ^^^ odd)
  let i18 ← lift (i17 &&& places)
  let i19 ← clmul.part b r
  let i20 ← lift (core.num.U128.wrapping_mul low i19)
  ok (i18 ^^^ i20)

/-- [aggregate_verify::clmul::soft]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.soft (a : Std.U64) (b : Std.U64) : Result (Std.U64 × Std.U64) := do
  let i ← clmul.quarter a b 0#u32
  let i1 ← clmul.quarter a b 1#u32
  let i2 ← lift (i ^^^ i1)
  let i3 ← clmul.quarter a b 2#u32
  let i4 ← lift (i2 ^^^ i3)
  let i5 ← clmul.quarter a b 3#u32
  let p ← lift (i4 ^^^ i5)
  let i6 ← lift (UScalar.cast .U64 p)
  let i7 ← p >>> 64#i32
  let i8 ← lift (UScalar.cast .U64 i7)
  ok (i6, i8)

/-- [aggregate_verify::clmul::{aggregate_verify::clmul::imp::V}::mul]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.V.mul
  (HW : Bool) (I : Std.U8) (self : clmul.imp.V) (o : clmul.imp.V) :
  Result clmul.imp.V
  := do
  let a ← clmul.imp.V.get self
  let i ← lift (I &&& 1#u8)
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← Array.index_usize a i1
  let a1 ← clmul.imp.V.get o
  let i3 ← I >>> 4#i32
  let i4 ← lift (UScalar.cast .Usize i3)
  let i5 ← Array.index_usize a1 i4
  let (lo, hi) ← clmul.soft i2 i5
  clmul.imp.V.new lo hi

/-- [aggregate_verify::clmul::imp::{impl core::clone::Clone for aggregate_verify::clmul::imp::V}::clone]:
    Source: 'aggregate/verify/src/clmul.rs' -/
def _root_.aggregate_verify.clmul.imp.V.Insts.CoreCloneClone.clone
  (self : clmul.imp.V) : Result clmul.imp.V := do
  ok self

/-- Trait implementation: [aggregate_verify::clmul::imp::{impl core::clone::Clone for aggregate_verify::clmul::imp::V}]
    Source: 'aggregate/verify/src/clmul.rs' -/
@[reducible]
def _root_.aggregate_verify.clmul.imp.V.Insts.CoreCloneClone : core.clone.Clone clmul.imp.V := {
  clone := clmul.imp.V.Insts.CoreCloneClone.clone
}

end aggregate_verify
