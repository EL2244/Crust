-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::fp::BITS]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fp.BITS : Std.U32 := 41#u32

/-- [aggregate_flat_verify_registered::fp::GAP]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fp.GAP : Std.U64 := 1318911#u64

/-- [aggregate_flat_verify_registered::fp::P]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.fp.P : Result Std.U64 := do let i ← 1#u64 <<< fp.BITS
                                                                        i - fp.GAP

/-- [aggregate_flat_verify_registered::fp::DEGREE]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fp.DEGREE : Std.Usize := 5#usize

/-- [aggregate_flat_verify_registered::fp::NONRESIDUE]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fp.NONRESIDUE : Std.U64 := 2#u64

/-- [aggregate_flat_verify_registered::fp::addp]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.addp (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let s ← a + b
  let i ← fp.P
  if s >= i
  then let i1 ← fp.P
       s - i1
  else ok s

/-- [aggregate_flat_verify_registered::fp::subp]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.subp (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  if a >= b
  then a - b
  else let i ← fp.P
       let i1 ← a + i
       i1 - b

/-- [aggregate_flat_verify_registered::fp::reduce::LOW]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.fp.reduce.LOW : Result Std.U64 := do let i ← 1#u64 <<< fp.BITS
                                                                                 i - 1#u64

/-- [aggregate_flat_verify_registered::fp::reduce]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.reduce (x : Std.U128) : Result Std.U64 := do
  let i ← x >>> fp.BITS
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← lift (UScalar.cast .U128 fp.GAP)
  let i4 ← i2 * i3
  let i5 ← lift (UScalar.cast .U64 x)
  let i6 ← fp.reduce.LOW
  let i7 ← lift (i5 &&& i6)
  let i8 ← lift (UScalar.cast .U128 i7)
  let x1 ← i4 + i8
  let i9 ← x1 >>> fp.BITS
  let i10 ← lift (UScalar.cast .U64 i9)
  let i11 ← i10 * fp.GAP
  let i12 ← lift (UScalar.cast .U64 x1)
  let i13 ← fp.reduce.LOW
  let i14 ← lift (i12 &&& i13)
  let x2 ← i11 + i14
  let i15 ← x2 >>> fp.BITS
  let i16 ← i15 * fp.GAP
  let i17 ← fp.reduce.LOW
  let i18 ← lift (x2 &&& i17)
  let x3 ← i16 + i18
  let i19 ← x3 >>> fp.BITS
  let i20 ← i19 * fp.GAP
  let i21 ← fp.reduce.LOW
  let i22 ← lift (x3 &&& i21)
  let x4 ← i20 + i22
  let i23 ← fp.P
  if x4 >= i23
  then let i24 ← fp.P
       x4 - i24
  else ok x4

/-- [aggregate_flat_verify_registered::fp::mulp]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.mulp (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let i2 ← i * i1
  fp.reduce i2

/-- [aggregate_flat_verify_registered::fp::{impl core::clone::Clone for aggregate_flat_verify_registered::fp::Fp}::clone]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreCloneClone.clone (self : fp.Fp) : Result fp.Fp := do
  ok self

/-- Trait implementation: [aggregate_flat_verify_registered::fp::{impl core::clone::Clone for aggregate_flat_verify_registered::fp::Fp}]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreCloneClone : core.clone.Clone fp.Fp := {
  clone := fp.Fp.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_flat_verify_registered::fp::{impl core::marker::Copy for aggregate_flat_verify_registered::fp::Fp}]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreMarkerCopy : core.marker.Copy fp.Fp := {
  cloneInst := fp.Fp.Insts.CoreCloneClone
}

/-- [aggregate_flat_verify_registered::fp::{impl core::cmp::PartialEq<aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::eq]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreCmpPartialEqFp.eq
  (self : fp.Fp) (other : fp.Fp) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::add]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithAddFpFp.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp) (o : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × fp.Fp ×
    (Array Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize self t
    let i1 ← Array.index_usize o t
    let i2 ← fp.addp i i1
    let a ← Array.update out t i2
    ok (cont (iter1, self, o, a))

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::add]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithAddFpFp.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp) (o : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, self1, o1, out1) =>
      fp.Fp.Insts.CoreOpsArithAddFpFp.add_loop.body iter1 self1 o1 out1)
    (iter, self, o, out)

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::add]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithAddFpFp.add
  (self : fp.Fp) (o : fp.Fp) : Result fp.Fp := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    fp.Fp.Insts.CoreOpsArithAddFpFp.add_loop
      { start := 0#usize, «end» := fp.DEGREE } self o out
  ok out1

/-- Trait implementation: [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Add<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithAddFpFp : core.ops.arith.Add fp.Fp fp.Fp fp.Fp := {
  add := fp.Fp.Insts.CoreOpsArithAddFpFp.add
}

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::sub]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithSubFpFp.sub_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp) (o : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × fp.Fp ×
    (Array Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize self t
    let i1 ← Array.index_usize o t
    let i2 ← fp.subp i i1
    let a ← Array.update out t i2
    ok (cont (iter1, self, o, a))

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::sub]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithSubFpFp.sub_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp) (o : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, self1, o1, out1) =>
      fp.Fp.Insts.CoreOpsArithSubFpFp.sub_loop.body iter1 self1 o1 out1)
    (iter, self, o, out)

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::sub]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithSubFpFp.sub
  (self : fp.Fp) (o : fp.Fp) : Result fp.Fp := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    fp.Fp.Insts.CoreOpsArithSubFpFp.sub_loop
      { start := 0#usize, «end» := fp.DEGREE } self o out
  ok out1

/-- Trait implementation: [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Sub<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithSubFpFp : core.ops.arith.Sub fp.Fp fp.Fp fp.Fp := {
  sub := fp.Fp.Insts.CoreOpsArithSubFpFp.sub
}

/-- [aggregate_flat_verify_registered::fp::coordinate]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.coordinate_loop.body
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize) (a : fp.Fp)
  (b : fp.Fp) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × fp.Fp ×
    Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let y ←
      if u <= t
      then do
           let i ← t - u
           Array.index_usize b i
      else
        do
        let i ← t + fp.DEGREE
        let i1 ← i - u
        let i2 ← Array.index_usize b i1
        fp.NONRESIDUE * i2
    let i ← Array.index_usize a u
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← lift (UScalar.cast .U128 y)
    let i3 ← i1 * i2
    let sum1 ← sum + i3
    ok (cont (iter1, a, b, sum1))

/-- [aggregate_flat_verify_registered::fp::coordinate]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.coordinate_loop
  (iter : core.ops.range.Range Std.Usize) (a : fp.Fp) (b : fp.Fp)
  (t : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, a1, b1, sum1) => fp.coordinate_loop.body t iter1 a1 b1 sum1)
    (iter, a, b, sum)

/-- [aggregate_flat_verify_registered::fp::coordinate]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.coordinate
  (a : fp.Fp) (b : fp.Fp) (t : Std.Usize) : Result Std.U64 := do
  let sum ←
    fp.coordinate_loop { start := 0#usize, «end» := fp.DEGREE } a b t 0#u128
  fp.reduce sum

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::mul]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithMulFpFp.mul_loop.body
  (self : fp.Fp) (o : fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some t =>
    let i ← fp.coordinate self o t
    let a ← Array.update out t i
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::mul]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithMulFpFp.mul_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp) (o : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => fp.Fp.Insts.CoreOpsArithMulFpFp.mul_loop.body self o
      iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}::mul]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithMulFpFp.mul
  (self : fp.Fp) (o : fp.Fp) : Result fp.Fp := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    fp.Fp.Insts.CoreOpsArithMulFpFp.mul_loop
      { start := 0#usize, «end» := fp.DEGREE } self o out
  ok out1

/-- Trait implementation: [aggregate_flat_verify_registered::fp::{impl core::ops::arith::Mul<aggregate_flat_verify_registered::fp::Fp, aggregate_flat_verify_registered::fp::Fp> for aggregate_flat_verify_registered::fp::Fp}]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fp.Fp.Insts.CoreOpsArithMulFpFp : core.ops.arith.Mul fp.Fp fp.Fp fp.Fp := {
  mul := fp.Fp.Insts.CoreOpsArithMulFpFp.mul
}

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::ZERO]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.fp.Fp.ZERO : fp.Fp := let a := Array.repeat 5#usize 0#u64
                                                                  a

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::base]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.base (x : Std.U64) : Result fp.Fp := do
  let a := Array.repeat 5#usize 0#u64
  let a1 ← Array.update a 0#usize x
  ok a1

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::ONE]
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.fp.Fp.ONE : Result fp.Fp := fp.Fp.base 1#u64

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::scale]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.Fp.scale_loop.body
  (x : Std.U64) (iter : core.ops.range.Range Std.Usize) (self : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × (Array
    Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize self t
    let i1 ← fp.mulp i x
    let a ← Array.update out t i1
    ok (cont (iter1, self, a))

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::scale]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.Fp.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp) (x : Std.U64)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, self1, out1) => fp.Fp.scale_loop.body x iter1 self1 out1)
    (iter, self, out)

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::scale]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.scale (self : fp.Fp) (x : Std.U64) : Result fp.Fp := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    fp.Fp.scale_loop { start := 0#usize, «end» := fp.DEGREE } self x out
  ok out1

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::times_x]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.Fp.times_x_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp × (Array
    Std.U64 5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ←
      if t = 0#usize
      then
        do
        let i1 ← fp.DEGREE - 1#usize
        let i2 ← Array.index_usize self i1
        fp.mulp fp.NONRESIDUE i2
      else do
           let i1 ← t - 1#usize
           Array.index_usize self i1
    let a ← Array.update out t i
    ok (cont (iter1, self, a))

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::times_x]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.Fp.times_x_loop
  (iter : core.ops.range.Range Std.Usize) (self : fp.Fp)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, self1, out1) => fp.Fp.times_x_loop.body iter1 self1 out1)
    (iter, self, out)

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::times_x]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.times_x (self : fp.Fp) : Result fp.Fp := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    fp.Fp.times_x_loop { start := 0#usize, «end» := fp.DEGREE } self out
  ok out1

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::from_words]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.Fp.from_words_loop.body
  (words1 : Array Std.U64 5#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    5#usize)) (Array Std.U64 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← Array.index_usize words1 t
    let i1 ← fp.P
    let i2 ← i % i1
    let a ← Array.update out t i2
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::from_words]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.Fp.from_words_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Array Std.U64 5#usize)
  (out : Array Std.U64 5#usize) :
  Result (Array Std.U64 5#usize)
  := do
  loop
    (fun (iter1, out1) => fp.Fp.from_words_loop.body words1 iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::fp::{aggregate_flat_verify_registered::fp::Fp}::from_words]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.Fp.from_words (words1 : Array Std.U64 5#usize) : Result fp.Fp := do
  let out := Array.repeat 5#usize 0#u64
  let out1 ←
    fp.Fp.from_words_loop { start := 0#usize, «end» := fp.DEGREE } words1 out
  ok out1

/-- [aggregate_flat_verify_registered::fp::split]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.split_loop.body
  (half : Std.Usize) (v : fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (t : Slice fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice fp.Fp)) (Slice
    fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let all ← Slice.index_usize t i
    let f ← Slice.index_usize t i
    let high ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f v
    let f1 ← fp.Fp.Insts.CoreOpsArithSubFpFp.sub all high
    let t1 ← Slice.update t i f1
    let i1 ← half + i
    let s ← Slice.update t1 i1 high
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_registered::fp::split]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.split_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice fp.Fp) (half : Std.Usize)
  (v : fp.Fp) :
  Result (Slice fp.Fp)
  := do
  loop
    (fun (iter1, t1) => fp.split_loop.body half v iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_registered::fp::split]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.fp.split
  (t : Slice fp.Fp) (half : Std.Usize) (v : fp.Fp) : Result (Slice fp.Fp) := do
  fp.split_loop { start := 0#usize, «end» := half } t half v

/-- [aggregate_flat_verify_registered::fp::eq_table_scaled]: loop body 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.fp.eq_table_scaled_loop.body
  (p : Slice fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    fp.Fp)) (alloc.vec.Vec fp.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let i ← 1#usize <<< k
    let f ← Slice.index_usize p k
    let s1 ← fp.split s i f
    let t1 := deref_mut_back s1
    ok (cont (iter1, t1))

/-- [aggregate_flat_verify_registered::fp::eq_table_scaled]: loop 0:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.fp.eq_table_scaled_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice fp.Fp)
  (t : alloc.vec.Vec fp.Fp) :
  Result (alloc.vec.Vec fp.Fp)
  := do
  loop
    (fun (iter1, t1) => fp.eq_table_scaled_loop.body p iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_registered::fp::eq_table_scaled]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.eq_table_scaled
  (p : Slice fp.Fp) (scale : fp.Fp) : Result (alloc.vec.Vec fp.Fp) := do
  let i := Slice.len p
  let i1 ← 1#usize <<< i
  let t ← alloc.vec.from_elem fp.Fp.Insts.CoreCloneClone fp.Fp.ZERO i1
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fp.Fp) t
      0#usize
  let i2 := Slice.len p
  let t1 := index_mut_back scale
  fp.eq_table_scaled_loop { start := 0#usize, «end» := i2 } p t1

/-- [aggregate_flat_verify_registered::fp::eq_table]:
    Source: 'aggregate/flat-verify/src/fp.rs' -/
def _root_.aggregate_flat_verify_registered.fp.eq_table (p : Slice fp.Fp) : Result (alloc.vec.Vec fp.Fp) := do
  let f ← fp.Fp.ONE
  fp.eq_table_scaled p f

end aggregate_flat_verify_registered
