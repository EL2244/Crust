-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::times_y]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.times_y (k : Std.U64) : Result e.E := do
  let a := Array.repeat 4#usize 0#u64
  let a1 ← Array.update a 1#usize k
  ok a1

/-- [aggregate_flat_verify_203::e::reduce]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.reduce (p : Std.U128) : Result Std.U64 := do
  let lo ← lift (UScalar.cast .U64 p)
  let i ← p >>> 64#i32
  let hi ← lift (UScalar.cast .U64 i)
  let i1 ← hi >>> 63#i32
  let i2 ← lift (hi ^^^ i1)
  let i3 ← hi >>> 61#i32
  let i4 ← lift (i2 ^^^ i3)
  let i5 ← hi >>> 60#i32
  let t ← lift (i4 ^^^ i5)
  let i6 ← lift (lo ^^^ t)
  let i7 ← t <<< 1#i32
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← t <<< 3#i32
  let i10 ← lift (i8 ^^^ i9)
  let i11 ← t <<< 4#i32
  ok (i10 ^^^ i11)

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::PlainAcc}::reduce]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.PlainAcc.reduce (self : e.PlainAcc) : Result e.E := do
  let i ← Array.index_usize self 0#usize
  let i1 ← e.reduce i
  let i2 ← Array.index_usize self 1#usize
  let i3 ← e.reduce i2
  let i4 ← Array.index_usize self 2#usize
  let i5 ← e.reduce i4
  let i6 ← Array.index_usize self 3#usize
  let i7 ← e.reduce i6
  ok (Array.make 4#usize [ i1, i3, i5, i7 ])

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::PlainAcc}::add]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.PlainAcc.add
  (self : e.PlainAcc) (p : Array Std.U128 4#usize) : Result e.PlainAcc := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize p 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize p 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize p 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize self 3#usize
  let i10 ← Array.index_usize p 3#usize
  let i11 ← lift (i9 ^^^ i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [aggregate_flat_verify_203::e::part]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.part (w : Std.U64) (k : Std.U32) : Result Std.U128 := do
  let i ← k % 4#u32
  let i1 ← 1229782938247303441#u64 <<< i
  let i2 ← lift (w &&& i1)
  ok (UScalar.cast .U128 i2)

/-- [aggregate_flat_verify_203::e::quarter]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.quarter (a : Std.U64) (b : Std.U64) (r : Std.U32) : Result Std.U128 := do
  let i ← lift (a &&& 15#u64)
  let low ← lift (UScalar.cast .U128 i)
  let i1 ← lift (~~~ 15#u64)
  let high ← lift (a &&& i1)
  let i2 ← e.part high 0#u32
  let i3 ← e.part b r
  let i4 ← lift (core.num.U128.wrapping_mul i2 i3)
  let i5 ← e.part high 2#u32
  let i6 ← r + 2#u32
  let i7 ← e.part b i6
  let i8 ← lift (core.num.U128.wrapping_mul i5 i7)
  let even ← lift (i4 ^^^ i8)
  let i9 ← e.part high 1#u32
  let i10 ← r + 3#u32
  let i11 ← e.part b i10
  let i12 ← lift (core.num.U128.wrapping_mul i9 i11)
  let i13 ← e.part high 3#u32
  let i14 ← r + 1#u32
  let i15 ← e.part b i14
  let i16 ← lift (core.num.U128.wrapping_mul i13 i15)
  let odd ← lift (i12 ^^^ i16)
  let places ← 22685491128062564230891640495451214097#u128 <<< r
  let i17 ← lift (even ^^^ odd)
  let i18 ← lift (i17 &&& places)
  let i19 ← e.part b r
  let i20 ← lift (core.num.U128.wrapping_mul low i19)
  ok (i18 ^^^ i20)

/-- [aggregate_flat_verify_203::e::clmul_plain]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.clmul_plain (a : Std.U64) (b : Std.U64) : Result Std.U128 := do
  let i ← e.quarter a b 0#u32
  let i1 ← e.quarter a b 1#u32
  let front ← lift (i ^^^ i1)
  let i2 ← e.quarter a b 2#u32
  let i3 ← e.quarter a b 3#u32
  let back ← lift (i2 ^^^ i3)
  ok (front ^^^ back)

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::PlainAcc}::add_prod_k]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.PlainAcc.add_prod_k
  (self : e.PlainAcc) (a : e.E) (k : Std.U64) : Result e.PlainAcc := do
  let i ← Array.index_usize a 0#usize
  let i1 ← e.clmul_plain i k
  let i2 ← Array.index_usize a 1#usize
  let i3 ← e.clmul_plain i2 k
  let i4 ← Array.index_usize a 2#usize
  let i5 ← e.clmul_plain i4 k
  let i6 ← Array.index_usize a 3#usize
  let i7 ← e.clmul_plain i6 k
  e.PlainAcc.add self (Array.make 4#usize [ i1, i3, i5, i7 ])

/-- [aggregate_flat_verify_203::e::{impl core::default::Default for aggregate_flat_verify_203::e::PlainAcc}::default]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.PlainAcc.Insts.CoreDefaultDefault.default : Result e.PlainAcc := do
  let a := Array.repeat 4#usize 0#u128
  ok a

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::mul_k]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.mul_k (self : e.E) (k : Std.U64) : Result e.E := do
  let a ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let a1 ← e.PlainAcc.add_prod_k a self k
  e.PlainAcc.reduce a1

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::from_k]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.from_k (k : Std.U64) : Result e.E := do
  let a := Array.repeat 4#usize 0#u64
  let a1 ← Array.update a 0#usize k
  ok a1

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::ONE]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.e.E.ONE : Result e.E := e.E.from_k 1#u64

/-- [aggregate_flat_verify_203::e::{impl core::ops::arith::Add<aggregate_flat_verify_203::e::E, aggregate_flat_verify_203::e::E> for aggregate_flat_verify_203::e::E}::add]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreOpsArithAddEE.add (self : e.E) (o : e.E) : Result e.E := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize o 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize o 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize o 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize self 3#usize
  let i10 ← Array.index_usize o 3#usize
  let i11 ← lift (i9 ^^^ i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::plus_one]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.plus_one (self : e.E) : Result e.E := do
  let e1 ← e.E.ONE
  e.E.Insts.CoreOpsArithAddEE.add self e1

/-- [aggregate_flat_verify_203::e::fold]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.fold (c : Array Std.U128 7#usize) : Result (Array Std.U128 4#usize) := do
  let i ← Array.index_usize c 5#usize
  let i1 ← Array.index_usize c 6#usize
  let t ← lift (i ^^^ i1)
  let i2 ← Array.index_usize c 4#usize
  let i3 ← Array.index_usize c 5#usize
  let i4 ← lift (i2 ^^^ i3)
  let i5 ← Array.index_usize c 6#usize
  let u ← lift (i4 ^^^ i5)
  let i6 ← Array.index_usize c 0#usize
  let i7 ← lift (i6 ^^^ u)
  let i8 ← Array.index_usize c 1#usize
  let i9 ← Array.index_usize c 4#usize
  let i10 ← lift (i8 ^^^ i9)
  let i11 ← u <<< 1#i32
  let i12 ← lift (i10 ^^^ i11)
  let i13 ← Array.index_usize c 2#usize
  let i14 ← Array.index_usize c 5#usize
  let i15 ← lift (i13 ^^^ i14)
  let i16 ← t <<< 1#i32
  let i17 ← lift (i15 ^^^ i16)
  let i18 ← Array.index_usize c 3#usize
  let i19 ← Array.index_usize c 4#usize
  let i20 ← lift (i18 ^^^ i19)
  let i21 ← Array.index_usize c 5#usize
  let i22 ← lift (i20 ^^^ i21)
  let i23 ← Array.index_usize c 6#usize
  let i24 ← i23 <<< 1#i32
  let i25 ← lift (i22 ^^^ i24)
  ok (Array.make 4#usize [ i7, i12, i17, i25 ])

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::PlainAcc}::add_prod]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.PlainAcc.add_prod
  (self : e.PlainAcc) (a : e.E) (b : e.E) : Result e.PlainAcc := do
  let a0 ← Array.index_usize a 0#usize
  let a1 ← Array.index_usize a 1#usize
  let a2 ← Array.index_usize a 2#usize
  let a3 ← Array.index_usize a 3#usize
  let b0 ← Array.index_usize b 0#usize
  let b1 ← Array.index_usize b 1#usize
  let b2 ← Array.index_usize b 2#usize
  let b3 ← Array.index_usize b 3#usize
  let p0 ← e.clmul_plain a0 b0
  let p1 ← e.clmul_plain a1 b1
  let p2 ← e.clmul_plain a2 b2
  let p3 ← e.clmul_plain a3 b3
  let i ← lift (a0 ^^^ a1)
  let i1 ← lift (b0 ^^^ b1)
  let i2 ← e.clmul_plain i i1
  let i3 ← lift (i2 ^^^ p0)
  let low ← lift (i3 ^^^ p1)
  let i4 ← lift (a2 ^^^ a3)
  let i5 ← lift (b2 ^^^ b3)
  let i6 ← e.clmul_plain i4 i5
  let i7 ← lift (i6 ^^^ p2)
  let high ← lift (i7 ^^^ p3)
  let i8 ← lift (a0 ^^^ a2)
  let i9 ← lift (b0 ^^^ b2)
  let m0 ← e.clmul_plain i8 i9
  let i10 ← lift (a1 ^^^ a3)
  let i11 ← lift (b1 ^^^ b3)
  let m2 ← e.clmul_plain i10 i11
  let i12 ← lift (a0 ^^^ a1)
  let i13 ← lift (i12 ^^^ a2)
  let i14 ← lift (i13 ^^^ a3)
  let i15 ← lift (b0 ^^^ b1)
  let i16 ← lift (i15 ^^^ b2)
  let i17 ← lift (i16 ^^^ b3)
  let i18 ← e.clmul_plain i14 i17
  let i19 ← lift (i18 ^^^ m0)
  let m1 ← lift (i19 ^^^ m2)
  let i20 ← lift (p1 ^^^ m0)
  let i21 ← lift (i20 ^^^ p0)
  let i22 ← lift (i21 ^^^ p2)
  let i23 ← lift (m1 ^^^ low)
  let i24 ← lift (i23 ^^^ high)
  let i25 ← lift (m2 ^^^ p1)
  let i26 ← lift (i25 ^^^ p3)
  let i27 ← lift (i26 ^^^ p2)
  let a4 ← e.fold (Array.make 7#usize [ p0, low, i22, i24, i27, high, p3 ])
  e.PlainAcc.add self a4

/-- [aggregate_flat_verify_203::e::{impl core::ops::arith::Mul<aggregate_flat_verify_203::e::E, aggregate_flat_verify_203::e::E> for aggregate_flat_verify_203::e::E}::mul]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreOpsArithMulEE.mul (self : e.E) (o : e.E) : Result e.E := do
  let a ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let a1 ← e.PlainAcc.add_prod a self o
  e.PlainAcc.reduce a1

/-- [aggregate_flat_verify_203::e::{impl core::ops::arith::MulAssign<aggregate_flat_verify_203::e::E> for aggregate_flat_verify_203::e::E}::mul_assign]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreOpsArithMulAssignE.mul_assign
  (self : e.E) (o : e.E) : Result e.E := do
  e.E.Insts.CoreOpsArithMulEE.mul self o

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::ZERO]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.e.E.ZERO : e.E := let a := Array.repeat 4#usize 0#u64
                                                       a

/-- [aggregate_flat_verify_203::e::{impl core::ops::arith::AddAssign<aggregate_flat_verify_203::e::E> for aggregate_flat_verify_203::e::E}::add_assign]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreOpsArithAddAssignE.add_assign
  (self : e.E) (o : e.E) : Result e.E := do
  e.E.Insts.CoreOpsArithAddEE.add self o

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::PlainAcc}::add_square]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.PlainAcc.add_square
  (self : e.PlainAcc) (a : e.E) : Result e.PlainAcc := do
  let a0 ← Array.index_usize a 0#usize
  let a1 ← Array.index_usize a 1#usize
  let a2 ← Array.index_usize a 2#usize
  let a3 ← Array.index_usize a 3#usize
  let i ← e.clmul_plain a0 a0
  let i1 ← e.clmul_plain a1 a1
  let i2 ← e.clmul_plain a2 a2
  let i3 ← e.clmul_plain a3 a3
  let a4 ←
    e.fold (Array.make 7#usize [ i, 0#u128, i1, 0#u128, i2, 0#u128, i3 ])
  e.PlainAcc.add self a4

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::sq]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.sq (self : e.E) : Result e.E := do
  let a ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let a1 ← e.PlainAcc.add_square a self
  e.PlainAcc.reduce a1

/-- [aggregate_flat_verify_203::e::{impl core::clone::Clone for aggregate_flat_verify_203::e::E}::clone]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreCloneClone.clone (self : e.E) : Result e.E := do
  ok self

/-- Trait implementation: [aggregate_flat_verify_203::e::{impl core::clone::Clone for aggregate_flat_verify_203::e::E}]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreCloneClone : core.clone.Clone e.E := {
  clone := e.E.Insts.CoreCloneClone.clone
}

/-- [aggregate_flat_verify_203::e::plain::dot]: loop body 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.plain.dot_loop.body
  (a : Slice e.E) (b : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (sum : e.PlainAcc) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.PlainAcc)
    e.PlainAcc)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e1 ← Slice.index_usize a i
    let e2 ← Slice.index_usize b i
    let sum1 ← e.PlainAcc.add_prod sum e1 e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_203::e::plain::dot]: loop 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.plain.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice e.E) (b : Slice e.E)
  (sum : e.PlainAcc) :
  Result e.PlainAcc
  := do
  loop
    (fun (iter1, sum1) => e.plain.dot_loop.body a b iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_203::e::plain::dot]:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
def _root_.aggregate_flat_verify_203.e.plain.dot (a : Slice e.E) (b : Slice e.E) : Result e.E := do
  let sum ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i1
  let sum1 ← e.plain.dot_loop { start := 0#usize, «end» := i2 } a b sum
  e.PlainAcc.reduce sum1

/-- [aggregate_flat_verify_203::e::eq_at]: loop body 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.eq_at_loop.body
  (p : Slice e.E) (x : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (r : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some k =>
    let i ← x >>> k
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let e1 ← Slice.index_usize p k
      let r1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign r e1
      ok (cont (iter1, r1))
    else
      let e1 ← Slice.index_usize p k
      let e2 ← e.E.plus_one e1
      let r1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign r e2
      ok (cont (iter1, r1))

/-- [aggregate_flat_verify_203::e::eq_at]: loop 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.eq_at_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice e.E) (x : Std.Usize)
  (r : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, r1) => e.eq_at_loop.body p x iter1 r1)
    (iter, r)

/-- [aggregate_flat_verify_203::e::eq_at]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.eq_at (p : Slice e.E) (x : Std.Usize) : Result e.E := do
  let r ← e.E.ONE
  let i := Slice.len p
  e.eq_at_loop { start := 0#usize, «end» := i } p x r

/-- [aggregate_flat_verify_203::e::plain::split]: loop body 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.plain.split_loop.body
  (half : Std.Usize) (v : e.E) (iter : core.ops.range.Range Std.Usize)
  (t : Slice e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice e.E)) (Slice
    e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let all ← Slice.index_usize t i
    let e1 ← Slice.index_usize t i
    let high ← e.E.Insts.CoreOpsArithMulEE.mul e1 v
    let e2 ← e.E.Insts.CoreOpsArithAddEE.add all high
    let t1 ← Slice.update t i e2
    let i1 ← half + i
    let s ← Slice.update t1 i1 high
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_203::e::plain::split]: loop 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.plain.split_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice e.E) (half : Std.Usize)
  (v : e.E) :
  Result (Slice e.E)
  := do
  loop
    (fun (iter1, t1) => e.plain.split_loop.body half v iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_203::e::plain::split]:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.e.plain.split
  (t : Slice e.E) (half : Std.Usize) (v : e.E) : Result (Slice e.E) := do
  e.plain.split_loop { start := 0#usize, «end» := half } t half v

/-- [aggregate_flat_verify_203::e::plain::eq_table_scaled]: loop body 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.plain.eq_table_scaled_loop.body
  (p : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let i ← 1#usize <<< k
    let e1 ← Slice.index_usize p k
    let s1 ← e.plain.split s i e1
    let t1 := deref_mut_back s1
    ok (cont (iter1, t1))

/-- [aggregate_flat_verify_203::e::plain::eq_table_scaled]: loop 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.plain.eq_table_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice e.E)
  (t : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, t1) => e.plain.eq_table_scaled_loop.body p iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_203::e::plain::eq_table_scaled]:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
def _root_.aggregate_flat_verify_203.e.plain.eq_table_scaled
  (p : Slice e.E) (scale : e.E) : Result (alloc.vec.Vec e.E) := do
  let i := Slice.len p
  let i1 ← 1#usize <<< i
  let t ← alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO i1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice e.E) t
      0#usize
  let i2 := Slice.len p
  let t1 := index_mut_back scale
  e.plain.eq_table_scaled_loop { start := 0#usize, «end» := i2 } p t1

/-- [aggregate_flat_verify_203::e::eq_table]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.eq_table (p : Slice e.E) : Result (alloc.vec.Vec e.E) := do
  let e1 ← e.E.ONE
  e.plain.eq_table_scaled p e1

/-- [aggregate_flat_verify_203::e::WORDS]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.e.WORDS : Std.Usize := 4#usize

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::WORDS]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.e.E.WORDS : Std.Usize := e.WORDS

/-- Trait implementation: [aggregate_flat_verify_203::e::{impl core::marker::Copy for aggregate_flat_verify_203::e::E}]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreMarkerCopy : core.marker.Copy e.E := {
  cloneInst := e.E.Insts.CoreCloneClone
}

/-- [aggregate_flat_verify_203::e::{impl core::cmp::PartialEq<aggregate_flat_verify_203::e::E> for aggregate_flat_verify_203::e::E}::eq]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.Insts.CoreCmpPartialEqE.eq
  (self : e.E) (other : e.E) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- [aggregate_flat_verify_203::e::eq_eval]: loop body 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.eq_eval_loop.body
  (a : Slice e.E) (b : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (r : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some k =>
    let e1 ← Slice.index_usize a k
    let e2 ← Slice.index_usize b k
    let e3 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    let e4 ← e.E.plus_one e3
    let r1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign r e4
    ok (cont (iter1, r1))

/-- [aggregate_flat_verify_203::e::eq_eval]: loop 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.eq_eval_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice e.E) (b : Slice e.E)
  (r : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, r1) => e.eq_eval_loop.body a b iter1 r1)
    (iter, r)

/-- [aggregate_flat_verify_203::e::eq_eval]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.eq_eval (a : Slice e.E) (b : Slice e.E) : Result e.E := do
  let i := Slice.len a
  let i1 := Slice.len b
  massert (i = i1)
  let r ← e.E.ONE
  let i2 := Slice.len a
  e.eq_eval_loop { start := 0#usize, «end» := i2 } a b r

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::BITS]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.e.E.BITS : Result Std.Usize := 64#usize * e.WORDS

/-- [aggregate_flat_verify_203::e::plain::frob]: loop body 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.plain.frob_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some _ => let x1 ← e.E.sq x
              ok (cont (iter1, x1))

/-- [aggregate_flat_verify_203::e::plain::frob]: loop 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.plain.frob_loop
  (iter : core.ops.range.Range Std.Usize) (x : e.E) : Result e.E := do
  loop
    (fun (iter1, x1) => e.plain.frob_loop.body iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_203::e::plain::frob]:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
def _root_.aggregate_flat_verify_203.e.plain.frob (x : e.E) (k : Std.Usize) : Result e.E := do
  let i ← e.E.BITS
  let i1 ← k % i
  e.plain.frob_loop { start := 0#usize, «end» := i1 } x

/-- [aggregate_flat_verify_203::e::plain::inv]: loop body 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.plain.inv_loop.body
  (x : e.E) (iter : core.ops.range.Range Std.Usize) (r : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some _ =>
    let e1 ← e.E.sq r
    let r1 ← e.E.Insts.CoreOpsArithMulEE.mul e1 x
    ok (cont (iter1, r1))

/-- [aggregate_flat_verify_203::e::plain::inv]: loop 0:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.plain.inv_loop
  (iter : core.ops.range.Range Std.Usize) (x : e.E) (r : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, r1) => e.plain.inv_loop.body x iter1 r1)
    (iter, r)

/-- [aggregate_flat_verify_203::e::plain::inv]:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
def _root_.aggregate_flat_verify_203.e.plain.inv (x : e.E) : Result e.E := do
  let i ← e.E.BITS
  let r ← e.plain.inv_loop { start := 2#usize, «end» := i } x x
  e.E.sq r

/-- [aggregate_flat_verify_203::e::plain::mle]:
    Source: 'aggregate/flat-verify/src/e/plain.rs' -/
def _root_.aggregate_flat_verify_203.e.plain.mle (table : Slice e.E) (p : Slice e.E) : Result e.E := do
  let i := Slice.len table
  let i1 := Slice.len p
  let i2 ← 1#usize <<< i1
  massert (i <= i2)
  let e1 ← e.E.ONE
  let v ← e.plain.eq_table_scaled p e1
  let s := alloc.vec.Vec.deref v
  e.plain.dot table s

/-- [aggregate_flat_verify_203::e::mul_k]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.mul_k (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← e.clmul_plain a b
  e.reduce i

/-- [aggregate_flat_verify_203::e::CANTOR]: loop body 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.CANTOR_loop.body
  (b : Array Std.U64 64#usize) (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U64 64#usize) × Std.Usize) (Array Std.U64
    64#usize))
  := do
  if i > 0#usize
  then
    let i1 ← Array.index_usize b i
    let i2 ← Array.index_usize b i
    let i3 ← e.clmul_plain i1 i2
    let i4 ← e.reduce i3
    let i5 ← Array.index_usize b i
    let i6 ← i - 1#usize
    let i7 ← lift (i4 ^^^ i5)
    let a ← Array.update b i6 i7
    let i8 ← i - 1#usize
    ok (cont (a, i8))
  else ok (done b)

/-- [aggregate_flat_verify_203::e::CANTOR]: loop 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.CANTOR_loop
  (b : Array Std.U64 64#usize) (i : Std.Usize) :
  Result (Array Std.U64 64#usize)
  := do
  loop
    (fun (b1, i1) => e.CANTOR_loop.body b1 i1)
    (b, i)

/-- [aggregate_flat_verify_203::e::CANTOR]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_203.e.CANTOR : Result (Array Std.U64 64#usize) :=
  do
  let b := Array.repeat 64#usize 0#u64
  let a ← Array.update b 63#usize 11367992523182059956#u64
  e.CANTOR_loop a 63#usize

/-- [aggregate_flat_verify_203::e::cantor_point]: loop body 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.cantor_point_loop.body
  (m : Std.U64) (r : Std.U64) :
  Result (ControlFlow (Std.U64 × Std.U64) Std.U64)
  := do
  if m != 0#u64
  then
    let a ← e.CANTOR
    let i ← core.num.U64.trailing_zeros m
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ← Array.index_usize a i1
    let r1 ← lift (r ^^^ i2)
    let i3 ← m - 1#u64
    let m1 ← lift (m &&& i3)
    ok (cont (m1, r1))
  else ok (done r)

/-- [aggregate_flat_verify_203::e::cantor_point]: loop 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.cantor_point_loop (m : Std.U64) (r : Std.U64) : Result Std.U64 := do
  loop
    (fun (m1, r1) => e.cantor_point_loop.body m1 r1)
    (m, r)

/-- [aggregate_flat_verify_203::e::cantor_point]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_203.e.cantor_point (m : Std.U64) : Result Std.U64 := do
  e.cantor_point_loop m 0#u64

/-- Trait implementation: [aggregate_flat_verify_203::e::{impl core::cmp::PartialEq<aggregate_flat_verify_203::e::E> for aggregate_flat_verify_203::e::E}]
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[reducible]
impl_def e.E.Insts.CoreCmpPartialEqE : core.cmp.PartialEq e.E e.E := {
  eq := e.E.Insts.CoreCmpPartialEqE.eq
  ne := core.cmp.PartialEq.ne.trait_default e.E.Insts.CoreCmpPartialEqE
}

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::frob]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.frob (self : e.E) (k : Std.Usize) : Result e.E := do
  e.plain.frob self k

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::pow]: loop body 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.E.pow_loop.body
  (e1 : Std.U64) (r : e.E) (a : e.E) :
  Result (ControlFlow (Std.U64 × e.E × e.E) e.E)
  := do
  if e1 != 0#u64
  then
    let i ← lift (e1 &&& 1#u64)
    let r1 ←
      if i = 1#u64
      then e.E.Insts.CoreOpsArithMulAssignE.mul_assign r a
      else ok r
    let a1 ← e.E.sq a
    let e2 ← e1 >>> 1#i32
    ok (cont (e2, r1, a1))
  else ok (done r)

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::pow]: loop 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.E.pow_loop (e1 : Std.U64) (r : e.E) (a : e.E) : Result e.E := do
  loop
    (fun (e2, r1, a1) => e.E.pow_loop.body e2 r1 a1)
    (e1, r, a)

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::pow]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.pow (self : e.E) (e1 : Std.U64) : Result e.E := do
  let r ← e.E.ONE
  e.E.pow_loop e1 r self

/-- [aggregate_flat_verify_203::e::{aggregate_flat_verify_203::e::E}::inv]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.E.inv (self : e.E) : Result e.E := do
  e.plain.inv self

/-- [aggregate_flat_verify_203::e::products_before]: loop body 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.products_before_loop.body
  (x : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (before : alloc.vec.Vec e.E) (all : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    e.E) ((alloc.vec.Vec e.E) × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (before, all))
  | some k =>
    let before1 ← alloc.vec.Vec.push before all
    let e1 ← Slice.index_usize x k
    let all1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign all e1
    ok (cont (iter1, before1, all1))

/-- [aggregate_flat_verify_203::e::products_before]: loop 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.products_before_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice e.E)
  (before : alloc.vec.Vec e.E) (all : e.E) :
  Result ((alloc.vec.Vec e.E) × e.E)
  := do
  loop
    (fun (iter1, before1, all1) => e.products_before_loop.body x iter1 before1
      all1)
    (iter, before, all)

/-- [aggregate_flat_verify_203::e::products_before]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.products_before
  (x : Slice e.E) : Result ((alloc.vec.Vec e.E) × e.E) := do
  let i := Slice.len x
  let before := alloc.vec.Vec.with_capacity e.E i
  let all ← e.E.ONE
  let i1 := Slice.len x
  e.products_before_loop { start := 0#usize, «end» := i1 } x before all

/-- [aggregate_flat_verify_203::e::inverses]: loop body 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_203.e.inverses_loop.body
  (x : Slice e.E) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec e.E) (inverse : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    e.E) (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← n - 1#usize
    let k ← i - j
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) out k
    let own ← e.E.Insts.CoreOpsArithMulEE.mul e1 inverse
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice e.E) out k
    let e2 ← Slice.index_usize x k
    let inverse1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign inverse e2
    let out1 := index_mut_back own
    ok (cont (iter1, out1, inverse1))

/-- [aggregate_flat_verify_203::e::inverses]: loop 0:
    Source: 'aggregate/flat-verify/src/e.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_203.e.inverses_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice e.E)
  (out : alloc.vec.Vec e.E) (n : Std.Usize) (inverse : e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1, inverse1) => e.inverses_loop.body x n iter1 out1
      inverse1)
    (iter, out, inverse)

/-- [aggregate_flat_verify_203::e::inverses]:
    Source: 'aggregate/flat-verify/src/e.rs' -/
def _root_.aggregate_flat_verify_203.e.inverses (x : Slice e.E) : Result (Option (alloc.vec.Vec e.E)) := do
  let (out, all) ← e.products_before x
  let b ← e.E.Insts.CoreCmpPartialEqE.eq all e.E.ZERO
  if b
  then ok none
  else
    let n := Slice.len x
    let inverse ← e.E.inv all
    let out1 ← e.inverses_loop { start := 0#usize, «end» := n } x out n inverse
    ok (some out1)

end aggregate_flat_verify_203
