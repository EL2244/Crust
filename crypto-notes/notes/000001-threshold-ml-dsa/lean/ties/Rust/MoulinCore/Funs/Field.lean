-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Funs.Secret
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::field::Q]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.Q : Std.U32 := 8380417#u32

/-- [moulin_core::field::P]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.P : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 field.Q)
  let i1 ← 240#u64 * i
  let i2 ← 1#u64 <<< 13#i32
  let i3 ← i1 * i2
  i3 + 1#u64

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fq> for moulin_core::field::F8}::values]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.values
  (self : field.F8) : Result (Slice field.Fq) := do
  ok (Array.to_slice self)

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fq> for moulin_core::field::F8}::value]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.value
  (self : field.F8) (c : Std.Usize) : Result field.Fq := do
  Array.index_usize self c

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fq> for moulin_core::field::F8}::read]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.read
  (values : Slice field.Fq) (i : Std.Usize) : Result field.F8 := do
  let i1 ← 8#usize * i
  let i2 ← 8#usize * i
  let i3 ← i2 + 8#usize
  let v ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      field.Fq) values { start := i1, «end» := i3 }
  let f ← Slice.index_usize v 0#usize
  let f1 ← Slice.index_usize v 1#usize
  let f2 ← Slice.index_usize v 2#usize
  let f3 ← Slice.index_usize v 3#usize
  let f4 ← Slice.index_usize v 4#usize
  let f5 ← Slice.index_usize v 5#usize
  let f6 ← Slice.index_usize v 6#usize
  let f7 ← Slice.index_usize v 7#usize
  ok (Array.make 8#usize [ f, f1, f2, f3, f4, f5, f6, f7 ])

/-- [moulin_core::field::{moulin_core::field::Fq}::ONE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.Fq.ONE : field.Fq := 1#u32

/-- [moulin_core::field::{moulin_core::field::Fq}::ZERO]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.Fq.ZERO : field.Fq := 0#u32

/-- [moulin_core::field::{moulin_core::field::F8}::ONE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F8.ONE : field.F8 :=
  Array.make 8#usize [
    field.Fq.ONE, field.Fq.ZERO, field.Fq.ZERO, field.Fq.ZERO, field.Fq.ZERO,
    field.Fq.ZERO, field.Fq.ZERO, field.Fq.ZERO
    ]

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fq> for moulin_core::field::F8}::one]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.one : Result field.F8 := do
  ok field.F8.ONE

/-- [moulin_core::field::{impl core::clone::Clone for moulin_core::field::Fq}::clone]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreCloneClone.clone
  (self : field.Fq) : Result field.Fq := do
  ok self

/-- Trait implementation: [moulin_core::field::{impl core::clone::Clone for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreCloneClone : core.clone.Clone field.Fq := {
  clone := field.Fq.Insts.CoreCloneClone.clone
}

/-- [moulin_core::field::{moulin_core::field::F8}::ZERO]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F8.ZERO : field.F8 := let a := Array.repeat 8#usize field.Fq.ZERO
                                                   a

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fq> for moulin_core::field::F8}::zero]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.zero : Result field.F8 := do
  ok field.F8.ZERO

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fq> for moulin_core::field::F8}::DEGREE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F8.Insts.Moulin_coreFieldElementFq.DEGREE : Std.Usize := 8#usize

/-- [moulin_core::field::if_negative]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.if_negative (x : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let i ← x >>> 62#i32
  let i1 ← lift (core.num.U64.wrapping_sub 0#u64 i)
  ok (m &&& i1)

/-- [moulin_core::field::plus_q_if_negative]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.plus_q_if_negative (x : Std.U64) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 field.Q)
  let i1 ← field.if_negative x i
  let i2 ← lift (core.num.U64.wrapping_add x i1)
  let i3 ← lift (UScalar.cast .U32 i2)
  ok i3

/-- [moulin_core::field::{moulin_core::field::Fq}::reduce]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.reduce (x : Std.U64) : Result field.Fq := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← lift (UScalar.cast .U64 field.Q)
  let i2 ← core.num.U64.MAX / i1
  let i3 ← lift (UScalar.cast .U128 i2)
  let i4 ← i * i3
  let i5 ← i4 >>> 64#i32
  let k ← lift (UScalar.cast .U64 i5)
  let i6 ← lift (UScalar.cast .U64 field.Q)
  let i7 ← k * i6
  let i8 ← x - i7
  let i9 ← lift (UScalar.cast .U64 field.Q)
  let i10 ← lift (core.num.U64.wrapping_sub i8 i9)
  field.plus_q_if_negative i10

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::Fq, moulin_core::field::Fq> for moulin_core::field::Fq}::mul]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithMulFqFq.mul
  (self : field.Fq) (o : field.Fq) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 self)
  let i1 ← lift (UScalar.cast .U64 o)
  let i2 ← i * i1
  field.Fq.reduce i2

/-- [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::Fq, moulin_core::field::Fq> for moulin_core::field::Fq}::add]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq.add
  (self : field.Fq) (o : field.Fq) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 self)
  let i1 ← lift (UScalar.cast .U64 o)
  let i2 ← i + i1
  let i3 ← lift (UScalar.cast .U64 field.Q)
  let i4 ← lift (core.num.U64.wrapping_sub i2 i3)
  field.plus_q_if_negative i4

/-- [moulin_core::field::{moulin_core::field::Fq}::dot::BLOCK]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fq.dot.BLOCK : Result Std.Usize := 1#usize <<< 18#i32

/-- [moulin_core::field::shorter]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.shorter
  {F : Type} (a : Slice F) (b : Slice F) : Result Std.Usize := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i < i1
  then ok (Slice.len a)
  else ok (Slice.len b)

/-- [moulin_core::field::{moulin_core::field::Fq}::dot]: loop body 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fq.dot_loop0_loop0.body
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

/-- [moulin_core::field::{moulin_core::field::Fq}::dot]: loop 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fq.dot_loop0_loop0
  (a : Slice field.Fq) (b : Slice field.Fq) («end» : Std.Usize) (sum : Std.U64)
  (i : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (sum1, i1) => field.Fq.dot_loop0_loop0.body a b «end» sum1 i1)
    (sum, i)

/-- [moulin_core::field::{moulin_core::field::Fq}::dot]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fq.dot_loop0.body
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

/-- [moulin_core::field::{moulin_core::field::Fq}::dot]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fq.dot_loop0
  (a : Slice field.Fq) (b : Slice field.Fq) (count : Std.Usize)
  (whole : field.Fq) (start : Std.Usize) :
  Result field.Fq
  := do
  loop
    (fun (whole1, start1) => field.Fq.dot_loop0.body a b count whole1 start1)
    (whole, start)

/-- [moulin_core::field::{moulin_core::field::Fq}::dot]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.dot
  (a : Slice field.Fq) (b : Slice field.Fq) : Result field.Fq := do
  let count ← field.shorter a b
  field.Fq.dot_loop0 a b count field.Fq.ZERO 0#usize

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}::mul]: loop body 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0_loop0.body
  (c : Std.Usize) (self : field.F8) (row : Array field.Fq 8#usize)
  (s : Std.Usize) :
  Result (ControlFlow (field.F8 × (Array field.Fq 8#usize) × Std.Usize)
    (field.F8 × (Array field.Fq 8#usize)))
  := do
  if s < 8#usize
  then
    let f ←
      if s <= c
      then do
           let i ← c - s
           Array.index_usize self i
      else
        do
        let i ← 8#usize + c
        let i1 ← i - s
        let f1 ← Array.index_usize self i1
        field.Fq.Insts.CoreOpsArithMulFqFq.mul 5#u32 f1
    let a ← Array.update row s f
    let s1 ← s + 1#usize
    ok (cont (self, a, s1))
  else ok (done (self, row))

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}::mul]: loop 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0_loop0
  (self : field.F8) (c : Std.Usize) (row : Array field.Fq 8#usize)
  (s : Std.Usize) :
  Result (field.F8 × (Array field.Fq 8#usize))
  := do
  loop
    (fun (self1, row1, s1) =>
      field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0_loop0.body c self1 row1 s1)
    (self, row, s)

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}::mul]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0.body
  (self : field.F8) (o : field.F8) (product : Array field.Fq 8#usize)
  (c : Std.Usize) :
  Result (ControlFlow (field.F8 × field.F8 × (Array field.Fq 8#usize) ×
    Std.Usize) (Array field.Fq 8#usize))
  := do
  if c < 8#usize
  then
    let row := Array.repeat 8#usize field.Fq.ZERO
    let (self1, row1) ←
      field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0_loop0 self c row 0#usize
    let s ← lift (Array.to_slice row1)
    let s1 ← lift (Array.to_slice o)
    let f ← field.Fq.dot s s1
    let a ← Array.update product c f
    let c1 ← c + 1#usize
    ok (cont (self1, o, a, c1))
  else ok (done product)

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}::mul]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0
  (self : field.F8) (o : field.F8) (product : Array field.Fq 8#usize)
  (c : Std.Usize) :
  Result (Array field.Fq 8#usize)
  := do
  loop
    (fun (self1, o1, product1, c1) =>
      field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0.body self1 o1 product1 c1)
    (self, o, product, c)

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}::mul]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.CoreOpsArithMulF8F8.mul
  (self : field.F8) (o : field.F8) : Result field.F8 := do
  let product := Array.repeat 8#usize field.Fq.ZERO
  let product1 ←
    field.F8.Insts.CoreOpsArithMulF8F8.mul_loop0 self o product 0#usize
  ok product1

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreOpsArithMulF8F8 : core.ops.arith.Mul field.F8 field.F8
  field.F8 := {
  mul := field.F8.Insts.CoreOpsArithMulF8F8.mul
}

/-- [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::Fq, moulin_core::field::Fq> for moulin_core::field::Fq}::sub]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithSubFqFq.sub
  (self : field.Fq) (o : field.Fq) : Result field.Fq := do
  let i ← lift (UScalar.cast .U64 self)
  let i1 ← lift (UScalar.cast .U64 o)
  let i2 ← lift (core.num.U64.wrapping_sub i i1)
  field.plus_q_if_negative i2

/-- [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}::sub]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.CoreOpsArithSubF8F8.sub
  (self : field.F8) (o : field.F8) : Result field.F8 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize o 0#usize
  let f2 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize o 1#usize
  let f5 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize o 2#usize
  let f8 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f6 f7
  let f9 ← Array.index_usize self 3#usize
  let f10 ← Array.index_usize o 3#usize
  let f11 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f9 f10
  let f12 ← Array.index_usize self 4#usize
  let f13 ← Array.index_usize o 4#usize
  let f14 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f12 f13
  let f15 ← Array.index_usize self 5#usize
  let f16 ← Array.index_usize o 5#usize
  let f17 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f15 f16
  let f18 ← Array.index_usize self 6#usize
  let f19 ← Array.index_usize o 6#usize
  let f20 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f18 f19
  let f21 ← Array.index_usize self 7#usize
  let f22 ← Array.index_usize o 7#usize
  let f23 ← field.Fq.Insts.CoreOpsArithSubFqFq.sub f21 f22
  ok (Array.make 8#usize [ f2, f5, f8, f11, f14, f17, f20, f23 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreOpsArithSubF8F8 : core.ops.arith.Sub field.F8 field.F8
  field.F8 := {
  sub := field.F8.Insts.CoreOpsArithSubF8F8.sub
}

/-- [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}::add]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.CoreOpsArithAddF8F8.add
  (self : field.F8) (o : field.F8) : Result field.F8 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize o 0#usize
  let f2 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize o 1#usize
  let f5 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize o 2#usize
  let f8 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f6 f7
  let f9 ← Array.index_usize self 3#usize
  let f10 ← Array.index_usize o 3#usize
  let f11 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f9 f10
  let f12 ← Array.index_usize self 4#usize
  let f13 ← Array.index_usize o 4#usize
  let f14 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f12 f13
  let f15 ← Array.index_usize self 5#usize
  let f16 ← Array.index_usize o 5#usize
  let f17 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f15 f16
  let f18 ← Array.index_usize self 6#usize
  let f19 ← Array.index_usize o 6#usize
  let f20 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f18 f19
  let f21 ← Array.index_usize self 7#usize
  let f22 ← Array.index_usize o 7#usize
  let f23 ← field.Fq.Insts.CoreOpsArithAddFqFq.add f21 f22
  ok (Array.make 8#usize [ f2, f5, f8, f11, f14, f17, f20, f23 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::F8, moulin_core::field::F8> for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreOpsArithAddF8F8 : core.ops.arith.Add field.F8 field.F8
  field.F8 := {
  add := field.F8.Insts.CoreOpsArithAddF8F8.add
}

/-- [moulin_core::field::{impl core::default::Default for moulin_core::field::Fq}::default]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreDefaultDefault.default : Result field.Fq := do
  ok (core.default.DefaultU32.default)

/-- Trait implementation: [moulin_core::field::{impl core::default::Default for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreDefaultDefault : core.default.Default field.Fq := {
  default := field.Fq.Insts.CoreDefaultDefault.default
}

/-- [moulin_core::field::{impl core::default::Default for moulin_core::field::F8}::default]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.CoreDefaultDefault.default : Result field.F8 := do
  let a ←
    core.default.DefaultArray.default 8#usize field.Fq.Insts.CoreDefaultDefault
  ok a

/-- Trait implementation: [moulin_core::field::{impl core::default::Default for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreDefaultDefault : core.default.Default field.F8 := {
  default := field.F8.Insts.CoreDefaultDefault.default
}

/-- [moulin_core::field::{impl core::clone::Clone for moulin_core::field::F8}::clone]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.CoreCloneClone.clone
  (self : field.F8) : Result field.F8 := do
  ok self

/-- Trait implementation: [moulin_core::field::{impl core::clone::Clone for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreCloneClone : core.clone.Clone field.F8 := {
  clone := field.F8.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::field::{impl core::marker::Copy for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreMarkerCopy : core.marker.Copy field.F8 := {
  cloneInst := field.F8.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::field::{impl zeroize::DefaultIsZeroes for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.F8
  := {
  coremarkerCopyInst := field.F8.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.F8.Insts.CoreDefaultDefault
}

/-- [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::Fq> for moulin_core::field::Fq}::eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreCmpPartialEqFq.eq
  (self : field.Fq) (other : field.Fq) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::Fq> for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
impl_def field.Fq.Insts.CoreCmpPartialEqFq : core.cmp.PartialEq field.Fq
  field.Fq := {
  eq := field.Fq.Insts.CoreCmpPartialEqFq.eq
  ne := core.cmp.PartialEq.ne.trait_default field.Fq.Insts.CoreCmpPartialEqFq
}

/-- [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::F8> for moulin_core::field::F8}::eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.CoreCmpPartialEqF8.eq
  (self : field.F8) (other : field.F8) : Result Bool := do
  core.array.equality.PartialEqArray.eq field.Fq.Insts.CoreCmpPartialEqFq self
    other

/-- Trait implementation: [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::F8> for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
impl_def field.F8.Insts.CoreCmpPartialEqF8 : core.cmp.PartialEq field.F8
  field.F8 := {
  eq := field.F8.Insts.CoreCmpPartialEqF8.eq
  ne := core.cmp.PartialEq.ne.trait_default field.F8.Insts.CoreCmpPartialEqF8
}

/-- Trait implementation: [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fq> for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.Moulin_coreFieldElementFq : field.Element field.F8 field.Fq
  := {
  DEGREE := ok field.F8.Insts.Moulin_coreFieldElementFq.DEGREE
  coremarkerCopyInst := field.F8.Insts.CoreMarkerCopy
  corecmpPartialEqInst := field.F8.Insts.CoreCmpPartialEqF8
  coreopsarithAddInst := field.F8.Insts.CoreOpsArithAddF8F8
  coreopsarithSubInst := field.F8.Insts.CoreOpsArithSubF8F8
  coreopsarithMulInst := field.F8.Insts.CoreOpsArithMulF8F8
  zeroizeDefaultIsZeroesInst := field.F8.Insts.ZeroizeDefaultIsZeroes
  zero := field.F8.Insts.Moulin_coreFieldElementFq.zero
  one := field.F8.Insts.Moulin_coreFieldElementFq.one
  read := field.F8.Insts.Moulin_coreFieldElementFq.read
  value := field.F8.Insts.Moulin_coreFieldElementFq.value
  values := field.F8.Insts.Moulin_coreFieldElementFq.values
}

/-- [moulin_core::field::{moulin_core::field::Fq}::pow]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fq.pow_loop.body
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

/-- [moulin_core::field::{moulin_core::field::Fq}::pow]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fq.pow_loop
  (self : field.Fq) (e : Std.U32) (r : field.Fq) (i : Std.U32) :
  Result field.Fq
  := do
  loop
    (fun (r1, i1) => field.Fq.pow_loop.body self e r1 i1)
    (r, i)

/-- [moulin_core::field::{moulin_core::field::Fq}::pow]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.pow (self : field.Fq) (e : Std.U32) : Result field.Fq := do
  let i ← lift (core.num.U32.leading_zeros e)
  let i1 ← core.num.U32.BITS - i
  field.Fq.pow_loop self e field.Fq.ONE i1

/-- [moulin_core::field::{moulin_core::field::Fq}::inv]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.inv (self : field.Fq) : Result field.Fq := do
  let i ← field.Q - 2#u32
  field.Fq.pow self i

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::inv]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.inv
  (self : field.Fq) : Result field.Fq := do
  field.Fq.inv self

/-- [moulin_core::field::{moulin_core::field::Fq}::from_i64]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.from_i64 (x : Std.I64) : Result field.Fq := do
  let i ← lift (UScalar.hcast .I64 field.Q)
  let i1 ← x % i
  let i2 ← lift (UScalar.hcast .I64 field.Q)
  let i3 ← i1 + i2
  let i4 ← lift (UScalar.hcast .I64 field.Q)
  let i5 ← i3 % i4
  let i6 ← lift (IScalar.hcast .U32 i5)
  ok i6

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::small]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.small
  (x : Std.I64) : Result field.Fq := do
  field.Fq.from_i64 x

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::value]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.value
  (self : field.Fq) : Result Std.U64 := do
  ok (UScalar.cast .U64 self)

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::dot]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.dot
  (a : Slice field.Fq) (b : Slice field.Fq) : Result field.Fq := do
  field.Fq.dot a b

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::residue]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.residue
  (x : Std.U64) : Result field.Fq := do
  let i ← lift (UScalar.cast .U32 x)
  ok i

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::reduce]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.reduce
  (x : Std.U64) : Result field.Fq := do
  field.Fq.reduce x

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::ONE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.ONE : field.Fq := 1#u32

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::ZERO]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.ZERO : field.Fq := 0#u32

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::BITS]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.BITS : Std.U32 := 23#u32

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}::MODULUS]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar.MODULUS : Result Std.U64 :=
  ok (UScalar.cast .U64 field.Q)

/-- [moulin_core::field::{impl core::ops::arith::Neg<moulin_core::field::Fq> for moulin_core::field::Fq}::neg]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithNegFq.neg
  (self : field.Fq) : Result field.Fq := do
  field.Fq.Insts.CoreOpsArithSubFqFq.sub field.Fq.ZERO self

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Neg<moulin_core::field::Fq> for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithNegFq : core.ops.arith.Neg field.Fq field.Fq
  := {
  neg := field.Fq.Insts.CoreOpsArithNegFq.neg
}

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::Fq, moulin_core::field::Fq> for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithMulFqFq : core.ops.arith.Mul field.Fq field.Fq
  field.Fq := {
  mul := field.Fq.Insts.CoreOpsArithMulFqFq.mul
}

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::Fq, moulin_core::field::Fq> for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithSubFqFq : core.ops.arith.Sub field.Fq field.Fq
  field.Fq := {
  sub := field.Fq.Insts.CoreOpsArithSubFqFq.sub
}

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::Fq, moulin_core::field::Fq> for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreOpsArithAddFqFq : core.ops.arith.Add field.Fq field.Fq
  field.Fq := {
  add := field.Fq.Insts.CoreOpsArithAddFqFq.add
}

/-- Trait implementation: [moulin_core::field::{impl core::marker::Copy for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreMarkerCopy : core.marker.Copy field.Fq := {
  cloneInst := field.Fq.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::field::{impl zeroize::DefaultIsZeroes for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.Fq
  := {
  coremarkerCopyInst := field.Fq.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fq.Insts.CoreDefaultDefault
}

/-- [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::Fq}::assert_fields_are_eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Fq) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreCmpEq : core.cmp.Eq field.Fq := {
  partialEqInst := field.Fq.Insts.CoreCmpPartialEqFq
  assert_fields_are_eq := field.Fq.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldScalar : field.Scalar field.Fq := {
  MODULUS := field.Fq.Insts.Moulin_coreFieldScalar.MODULUS
  BITS := ok field.Fq.Insts.Moulin_coreFieldScalar.BITS
  ZERO := ok field.Fq.Insts.Moulin_coreFieldScalar.ZERO
  ONE := ok field.Fq.Insts.Moulin_coreFieldScalar.ONE
  coremarkerCopyInst := field.Fq.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fq.Insts.CoreDefaultDefault
  corecmpPartialEqInst := field.Fq.Insts.CoreCmpPartialEqFq
  corecmpEqInst := field.Fq.Insts.CoreCmpEq
  coreopsarithAddInst := field.Fq.Insts.CoreOpsArithAddFqFq
  coreopsarithSubInst := field.Fq.Insts.CoreOpsArithSubFqFq
  coreopsarithMulInst := field.Fq.Insts.CoreOpsArithMulFqFq
  coreopsarithNegInst := field.Fq.Insts.CoreOpsArithNegFq
  zeroizeDefaultIsZeroesInst := field.Fq.Insts.ZeroizeDefaultIsZeroes
  reduce := field.Fq.Insts.Moulin_coreFieldScalar.reduce
  residue := field.Fq.Insts.Moulin_coreFieldScalar.residue
  dot := field.Fq.Insts.Moulin_coreFieldScalar.dot
  value := field.Fq.Insts.Moulin_coreFieldScalar.value
  small := field.Fq.Insts.Moulin_coreFieldScalar.small
  inv := field.Fq.Insts.Moulin_coreFieldScalar.inv
}

/-- Trait implementation: [moulin_core::field::{impl moulin_core::field::Extended<moulin_core::field::F8> for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.Moulin_coreFieldExtendedF8 : field.Extended field.Fq
  field.F8 := {
  ScalarInst := field.Fq.Insts.Moulin_coreFieldScalar
  ElementInst := field.F8.Insts.Moulin_coreFieldElementFq
}

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F4}::values]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.values
  (self : field.F4) : Result (Slice field.Fp) := do
  ok (Array.to_slice self)

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F4}::value]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.value
  (self : field.F4) (c : Std.Usize) : Result field.Fp := do
  Array.index_usize self c

/-- [moulin_core::field::{moulin_core::field::F4}::at]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.at
  (values : Slice field.Fp) (i : Std.Usize) : Result field.F4 := do
  let i1 ← 4#usize * i
  let f ← Slice.index_usize values i1
  let i2 ← 4#usize * i
  let i3 ← i2 + 1#usize
  let f1 ← Slice.index_usize values i3
  let i4 ← 4#usize * i
  let i5 ← i4 + 2#usize
  let f2 ← Slice.index_usize values i5
  let i6 ← 4#usize * i
  let i7 ← i6 + 3#usize
  let f3 ← Slice.index_usize values i7
  ok (Array.make 4#usize [ f, f1, f2, f3 ])

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F4}::read]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.read
  (values : Slice field.Fp) (i : Std.Usize) : Result field.F4 := do
  field.F4.at values i

/-- [moulin_core::field::{moulin_core::field::Fp}::ZERO]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.Fp.ZERO : field.Fp := 0#u64

/-- [moulin_core::field::{moulin_core::field::F4}::of]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.of (x : field.Fp) : Result field.F4 := do
  ok (Array.make 4#usize [ x, field.Fp.ZERO, field.Fp.ZERO, field.Fp.ZERO ])

/-- [moulin_core::field::{moulin_core::field::Fp}::ONE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.Fp.ONE : field.Fp := 1#u64

/-- [moulin_core::field::{moulin_core::field::F4}::ONE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F4.ONE : Result field.F4 := field.F4.of field.Fp.ONE

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F4}::one]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.one : Result field.F4 := do
  field.F4.ONE

/-- [moulin_core::field::{impl core::clone::Clone for moulin_core::field::Fp}::clone]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreCloneClone.clone
  (self : field.Fp) : Result field.Fp := do
  ok self

/-- Trait implementation: [moulin_core::field::{impl core::clone::Clone for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreCloneClone : core.clone.Clone field.Fp := {
  clone := field.Fp.Insts.CoreCloneClone.clone
}

/-- [moulin_core::field::{moulin_core::field::F4}::ZERO]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F4.ZERO : field.F4 := let a := Array.repeat 4#usize field.Fp.ZERO
                                                   a

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F4}::zero]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.zero : Result field.F4 := do
  ok field.F4.ZERO

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F4}::DEGREE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F4.Insts.Moulin_coreFieldElementFp.DEGREE : Std.Usize := 4#usize

/-- [moulin_core::field::less_p]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.less_p (x : Std.U64) : Result Std.U64 := do
  let i ← field.P
  let y ← lift (core.num.U64.wrapping_sub x i)
  let i1 ← field.P
  let i2 ← field.if_negative y i1
  ok (core.num.U64.wrapping_add y i2)

/-- [moulin_core::field::BARRETT]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.BARRETT : Result Std.U64 := do
  let i ← 1#u128 <<< 104#i32
  let i1 ← field.P
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← i / i2
  ok (UScalar.cast .U64 i3)

/-- [moulin_core::field::{moulin_core::field::Fp}::reduce_wide]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.reduce_wide (x : Std.U128) : Result field.Fp := do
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

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::Fp, moulin_core::field::Fp> for moulin_core::field::Fp}::mul]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let i ← lift (UScalar.cast .U128 self)
  let i1 ← lift (UScalar.cast .U128 o)
  let i2 ← i * i1
  field.Fp.reduce_wide i2

/-- [moulin_core::field::{moulin_core::field::F4}::matrix]: loop body 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.F4.matrix_loop0_loop0.body
  (c : Std.Usize) (self : field.F4)
  (matrix : Array (Array field.Fp 4#usize) 4#usize) (s : Std.Usize) :
  Result (ControlFlow (field.F4 × (Array (Array field.Fp 4#usize) 4#usize) ×
    Std.Usize) (field.F4 × (Array (Array field.Fp 4#usize) 4#usize)))
  := do
  if s < 4#usize
  then
    let f ←
      if s <= c
      then do
           let i ← c - s
           Array.index_usize self i
      else
        do
        let i ← 4#usize + c
        let i1 ← i - s
        let f1 ← Array.index_usize self i1
        field.Fp.Insts.CoreOpsArithMulFpFp.mul 7#u64 f1
    let (a, index_mut_back) ← Array.index_mut_usize matrix c
    let a1 ← Array.update a s f
    let s1 ← s + 1#usize
    let a2 := index_mut_back a1
    ok (cont (self, a2, s1))
  else ok (done (self, matrix))

/-- [moulin_core::field::{moulin_core::field::F4}::matrix]: loop 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.F4.matrix_loop0_loop0
  (self : field.F4) (matrix : Array (Array field.Fp 4#usize) 4#usize)
  (c : Std.Usize) (s : Std.Usize) :
  Result (field.F4 × (Array (Array field.Fp 4#usize) 4#usize))
  := do
  loop
    (fun (self1, matrix1, s1) => field.F4.matrix_loop0_loop0.body c self1
      matrix1 s1)
    (self, matrix, s)

/-- [moulin_core::field::{moulin_core::field::F4}::matrix]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.F4.matrix_loop0.body
  (self : field.F4) (matrix : Array (Array field.Fp 4#usize) 4#usize)
  (c : Std.Usize) :
  Result (ControlFlow (field.F4 × (Array (Array field.Fp 4#usize) 4#usize) ×
    Std.Usize) (Array (Array field.Fp 4#usize) 4#usize))
  := do
  if c < 4#usize
  then
    let (self1, matrix1) ← field.F4.matrix_loop0_loop0 self matrix c 0#usize
    let c1 ← c + 1#usize
    ok (cont (self1, matrix1, c1))
  else ok (done matrix)

/-- [moulin_core::field::{moulin_core::field::F4}::matrix]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.F4.matrix_loop0
  (self : field.F4) (matrix : Array (Array field.Fp 4#usize) 4#usize)
  (c : Std.Usize) :
  Result (Array (Array field.Fp 4#usize) 4#usize)
  := do
  loop
    (fun (self1, matrix1, c1) => field.F4.matrix_loop0.body self1 matrix1 c1)
    (self, matrix, c)

/-- [moulin_core::field::{moulin_core::field::F4}::matrix]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.matrix
  (self : field.F4) : Result (Array (Array field.Fp 4#usize) 4#usize) := do
  let a := Array.repeat 4#usize field.Fp.ZERO
  let matrix := Array.repeat 4#usize a
  field.F4.matrix_loop0 self matrix 0#usize

/-- [moulin_core::field::{moulin_core::field::Fp}::times]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.times (self : field.Fp) (o : field.Fp) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U128 self)
  let i1 ← lift (UScalar.cast .U128 o)
  i * i1

/-- [moulin_core::field::{moulin_core::field::F4}::under]: loop body 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.F4.under_loop0_loop0.body
  (row : Array field.Fp 4#usize) (self : field.F4) (sum : Std.U128)
  (s : Std.Usize) :
  Result (ControlFlow (field.F4 × Std.U128 × Std.Usize) (field.F4 × Std.U128))
  := do
  if s < 4#usize
  then
    let f ← Array.index_usize row s
    let f1 ← Array.index_usize self s
    let i ← field.Fp.times f f1
    let sum1 ← lift (core.num.U128.wrapping_add sum i)
    let s1 ← s + 1#usize
    ok (cont (self, sum1, s1))
  else ok (done (self, sum))

/-- [moulin_core::field::{moulin_core::field::F4}::under]: loop 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.F4.under_loop0_loop0
  (self : field.F4) (row : Array field.Fp 4#usize) (sum : Std.U128)
  (s : Std.Usize) :
  Result (field.F4 × Std.U128)
  := do
  loop
    (fun (self1, sum1, s1) => field.F4.under_loop0_loop0.body row self1 sum1
      s1)
    (self, sum, s)

/-- [moulin_core::field::{moulin_core::field::F4}::under]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.F4.under_loop0.body
  (matrix : Array (Array field.Fp 4#usize) 4#usize) (self : field.F4)
  (product : Array field.Fp 4#usize) (c : Std.Usize) :
  Result (ControlFlow (field.F4 × (Array field.Fp 4#usize) × Std.Usize) (Array
    field.Fp 4#usize))
  := do
  if c < 4#usize
  then
    let row ← Array.index_usize matrix c
    let (self1, sum) ← field.F4.under_loop0_loop0 self row 0#u128 0#usize
    let f ← field.Fp.reduce_wide sum
    let a ← Array.update product c f
    let c1 ← c + 1#usize
    ok (cont (self1, a, c1))
  else ok (done product)

/-- [moulin_core::field::{moulin_core::field::F4}::under]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.F4.under_loop0
  (self : field.F4) (matrix : Array (Array field.Fp 4#usize) 4#usize)
  (product : Array field.Fp 4#usize) (c : Std.Usize) :
  Result (Array field.Fp 4#usize)
  := do
  loop
    (fun (self1, product1, c1) => field.F4.under_loop0.body matrix self1
      product1 c1)
    (self, product, c)

/-- [moulin_core::field::{moulin_core::field::F4}::under]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.under
  (self : field.F4) (matrix : Array (Array field.Fp 4#usize) 4#usize) :
  Result field.F4
  := do
  let product := Array.repeat 4#usize field.Fp.ZERO
  let product1 ← field.F4.under_loop0 self matrix product 0#usize
  ok product1

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F4, moulin_core::field::F4> for moulin_core::field::F4}::mul]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.CoreOpsArithMulF4F4.mul
  (self : field.F4) (o : field.F4) : Result field.F4 := do
  let a ← field.F4.matrix self
  field.F4.under o a

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F4, moulin_core::field::F4> for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreOpsArithMulF4F4 : core.ops.arith.Mul field.F4 field.F4
  field.F4 := {
  mul := field.F4.Insts.CoreOpsArithMulF4F4.mul
}

/-- [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::Fp, moulin_core::field::Fp> for moulin_core::field::Fp}::sub]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let x ← lift (core.num.U64.wrapping_sub self o)
  let i ← field.P
  let i1 ← field.if_negative x i
  let i2 ← lift (core.num.U64.wrapping_add x i1)
  ok i2

/-- [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::F4, moulin_core::field::F4> for moulin_core::field::F4}::sub]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.CoreOpsArithSubF4F4.sub
  (self : field.F4) (o : field.F4) : Result field.F4 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize o 0#usize
  let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize o 1#usize
  let f5 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize o 2#usize
  let f8 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f6 f7
  let f9 ← Array.index_usize self 3#usize
  let f10 ← Array.index_usize o 3#usize
  let f11 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f9 f10
  ok (Array.make 4#usize [ f2, f5, f8, f11 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::F4, moulin_core::field::F4> for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreOpsArithSubF4F4 : core.ops.arith.Sub field.F4 field.F4
  field.F4 := {
  sub := field.F4.Insts.CoreOpsArithSubF4F4.sub
}

/-- [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::Fp, moulin_core::field::Fp> for moulin_core::field::Fp}::add]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add
  (self : field.Fp) (o : field.Fp) : Result field.Fp := do
  let i ← lift (core.num.U64.wrapping_add self o)
  let i1 ← field.less_p i
  ok i1

/-- [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::F4, moulin_core::field::F4> for moulin_core::field::F4}::add]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.CoreOpsArithAddF4F4.add
  (self : field.F4) (o : field.F4) : Result field.F4 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize o 0#usize
  let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize o 1#usize
  let f5 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize o 2#usize
  let f8 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f6 f7
  let f9 ← Array.index_usize self 3#usize
  let f10 ← Array.index_usize o 3#usize
  let f11 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f9 f10
  ok (Array.make 4#usize [ f2, f5, f8, f11 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::F4, moulin_core::field::F4> for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreOpsArithAddF4F4 : core.ops.arith.Add field.F4 field.F4
  field.F4 := {
  add := field.F4.Insts.CoreOpsArithAddF4F4.add
}

/-- [moulin_core::field::{impl core::default::Default for moulin_core::field::Fp}::default]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreDefaultDefault.default : Result field.Fp := do
  ok (core.default.DefaultU64.default)

/-- Trait implementation: [moulin_core::field::{impl core::default::Default for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreDefaultDefault : core.default.Default field.Fp := {
  default := field.Fp.Insts.CoreDefaultDefault.default
}

/-- [moulin_core::field::{impl core::default::Default for moulin_core::field::F4}::default]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.CoreDefaultDefault.default : Result field.F4 := do
  let a ←
    core.default.DefaultArray.default 4#usize field.Fp.Insts.CoreDefaultDefault
  ok a

/-- Trait implementation: [moulin_core::field::{impl core::default::Default for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreDefaultDefault : core.default.Default field.F4 := {
  default := field.F4.Insts.CoreDefaultDefault.default
}

/-- [moulin_core::field::{impl core::clone::Clone for moulin_core::field::F4}::clone]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.CoreCloneClone.clone
  (self : field.F4) : Result field.F4 := do
  ok self

/-- Trait implementation: [moulin_core::field::{impl core::clone::Clone for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreCloneClone : core.clone.Clone field.F4 := {
  clone := field.F4.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::field::{impl core::marker::Copy for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreMarkerCopy : core.marker.Copy field.F4 := {
  cloneInst := field.F4.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::field::{impl zeroize::DefaultIsZeroes for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.F4
  := {
  coremarkerCopyInst := field.F4.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.F4.Insts.CoreDefaultDefault
}

/-- [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::Fp> for moulin_core::field::Fp}::eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq
  (self : field.Fp) (other : field.Fp) : Result Bool := do
  ok (self = other)

/-- Trait implementation: [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::Fp> for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
impl_def field.Fp.Insts.CoreCmpPartialEqFp : core.cmp.PartialEq field.Fp
  field.Fp := {
  eq := field.Fp.Insts.CoreCmpPartialEqFp.eq
  ne := core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp
}

/-- [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::F4> for moulin_core::field::F4}::eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.CoreCmpPartialEqF4.eq
  (self : field.F4) (other : field.F4) : Result Bool := do
  core.array.equality.PartialEqArray.eq field.Fp.Insts.CoreCmpPartialEqFp self
    other

/-- Trait implementation: [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::F4> for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
impl_def field.F4.Insts.CoreCmpPartialEqF4 : core.cmp.PartialEq field.F4
  field.F4 := {
  eq := field.F4.Insts.CoreCmpPartialEqF4.eq
  ne := core.cmp.PartialEq.ne.trait_default field.F4.Insts.CoreCmpPartialEqF4
}

/-- Trait implementation: [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.Moulin_coreFieldElementFp : field.Element field.F4 field.Fp
  := {
  DEGREE := ok field.F4.Insts.Moulin_coreFieldElementFp.DEGREE
  coremarkerCopyInst := field.F4.Insts.CoreMarkerCopy
  corecmpPartialEqInst := field.F4.Insts.CoreCmpPartialEqF4
  coreopsarithAddInst := field.F4.Insts.CoreOpsArithAddF4F4
  coreopsarithSubInst := field.F4.Insts.CoreOpsArithSubF4F4
  coreopsarithMulInst := field.F4.Insts.CoreOpsArithMulF4F4
  zeroizeDefaultIsZeroesInst := field.F4.Insts.ZeroizeDefaultIsZeroes
  zero := field.F4.Insts.Moulin_coreFieldElementFp.zero
  one := field.F4.Insts.Moulin_coreFieldElementFp.one
  read := field.F4.Insts.Moulin_coreFieldElementFp.read
  value := field.F4.Insts.Moulin_coreFieldElementFp.value
  values := field.F4.Insts.Moulin_coreFieldElementFp.values
}

/-- [moulin_core::field::{moulin_core::field::Fp}::pow]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fp.pow_loop.body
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

/-- [moulin_core::field::{moulin_core::field::Fp}::pow]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fp.pow_loop
  (self : field.Fp) (e : Std.U64) (r : field.Fp) (i : Std.U32) :
  Result field.Fp
  := do
  loop
    (fun (r1, i1) => field.Fp.pow_loop.body self e r1 i1)
    (r, i)

/-- [moulin_core::field::{moulin_core::field::Fp}::pow]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.pow (self : field.Fp) (e : Std.U64) : Result field.Fp := do
  let i ← lift (core.num.U64.leading_zeros e)
  let i1 ← core.num.U64.BITS - i
  field.Fp.pow_loop self e field.Fp.ONE i1

/-- [moulin_core::field::{moulin_core::field::Fp}::inv]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.inv (self : field.Fp) : Result field.Fp := do
  let i ← field.P
  let i1 ← i - 2#u64
  field.Fp.pow self i1

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::inv]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.inv
  (self : field.Fp) : Result field.Fp := do
  field.Fp.inv self

/-- [moulin_core::field::{moulin_core::field::Fp}::from_i64]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.from_i64 (x : Std.I64) : Result field.Fp := do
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

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::small]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.small
  (x : Std.I64) : Result field.Fp := do
  field.Fp.from_i64 x

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::value]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.value
  (self : field.Fp) : Result Std.U64 := do
  ok self

/-- [moulin_core::field::WORD]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.WORD : Result Std.U128 := do
  let i ← 1#u128 <<< 64#i32
  let i1 ← field.P
  let i2 ← lift (UScalar.cast .U128 i1)
  i % i2

/-- [moulin_core::field::{moulin_core::field::Fp}::reduce_sum]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.reduce_sum (x : Std.U128) : Result field.Fp := do
  let i ← x >>> 64#i32
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← field.WORD
  let i4 ← i2 * i3
  let i5 ← lift (UScalar.cast .U64 x)
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← lift (core.num.U128.wrapping_add i4 i6)
  field.Fp.reduce_wide i7

/-- [moulin_core::field::{moulin_core::field::Fp}::dot]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fp.dot_loop.body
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

/-- [moulin_core::field::{moulin_core::field::Fp}::dot]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fp.dot_loop
  (a : Slice field.Fp) (b : Slice field.Fp) (count : Std.Usize)
  (sum : Std.U128) (i : Std.Usize) :
  Result Std.U128
  := do
  loop
    (fun (sum1, i1) => field.Fp.dot_loop.body a b count sum1 i1)
    (sum, i)

/-- [moulin_core::field::{moulin_core::field::Fp}::dot]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.dot
  (a : Slice field.Fp) (b : Slice field.Fp) : Result field.Fp := do
  let count ← field.shorter a b
  let sum ← field.Fp.dot_loop a b count 0#u128 0#usize
  field.Fp.reduce_sum sum

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::dot]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.dot
  (a : Slice field.Fp) (b : Slice field.Fp) : Result field.Fp := do
  field.Fp.dot a b

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::residue]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.residue
  (x : Std.U64) : Result field.Fp := do
  ok x

/-- [moulin_core::field::{moulin_core::field::Fp}::reduce]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.reduce (x : Std.U64) : Result field.Fp := do
  let i ← lift (UScalar.cast .U128 x)
  field.Fp.reduce_wide i

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::reduce]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.reduce
  (x : Std.U64) : Result field.Fp := do
  field.Fp.reduce x

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::ONE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.ONE : field.Fp := 1#u64

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::ZERO]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.ZERO : field.Fp := 0#u64

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::BITS]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.BITS : Std.U32 := 44#u32

/-- [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}::MODULUS]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS : Result Std.U64 := field.P

/-- [moulin_core::field::{impl core::ops::arith::Neg<moulin_core::field::Fp> for moulin_core::field::Fp}::neg]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithNegFp.neg
  (self : field.Fp) : Result field.Fp := do
  field.Fp.Insts.CoreOpsArithSubFpFp.sub field.Fp.ZERO self

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Neg<moulin_core::field::Fp> for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithNegFp : core.ops.arith.Neg field.Fp field.Fp
  := {
  neg := field.Fp.Insts.CoreOpsArithNegFp.neg
}

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::Fp, moulin_core::field::Fp> for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp : core.ops.arith.Mul field.Fp field.Fp
  field.Fp := {
  mul := field.Fp.Insts.CoreOpsArithMulFpFp.mul
}

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::Fp, moulin_core::field::Fp> for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp : core.ops.arith.Sub field.Fp field.Fp
  field.Fp := {
  sub := field.Fp.Insts.CoreOpsArithSubFpFp.sub
}

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::Fp, moulin_core::field::Fp> for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp : core.ops.arith.Add field.Fp field.Fp
  field.Fp := {
  add := field.Fp.Insts.CoreOpsArithAddFpFp.add
}

/-- Trait implementation: [moulin_core::field::{impl core::marker::Copy for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreMarkerCopy : core.marker.Copy field.Fp := {
  cloneInst := field.Fp.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_core::field::{impl zeroize::DefaultIsZeroes for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.Fp
  := {
  coremarkerCopyInst := field.Fp.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fp.Insts.CoreDefaultDefault
}

/-- [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::Fp}::assert_fields_are_eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Fp) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreCmpEq : core.cmp.Eq field.Fp := {
  partialEqInst := field.Fp.Insts.CoreCmpPartialEqFp
  assert_fields_are_eq := field.Fp.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_core::field::{impl moulin_core::field::Scalar for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldScalar : field.Scalar field.Fp := {
  MODULUS := field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  BITS := ok field.Fp.Insts.Moulin_coreFieldScalar.BITS
  ZERO := ok field.Fp.Insts.Moulin_coreFieldScalar.ZERO
  ONE := ok field.Fp.Insts.Moulin_coreFieldScalar.ONE
  coremarkerCopyInst := field.Fp.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fp.Insts.CoreDefaultDefault
  corecmpPartialEqInst := field.Fp.Insts.CoreCmpPartialEqFp
  corecmpEqInst := field.Fp.Insts.CoreCmpEq
  coreopsarithAddInst := field.Fp.Insts.CoreOpsArithAddFpFp
  coreopsarithSubInst := field.Fp.Insts.CoreOpsArithSubFpFp
  coreopsarithMulInst := field.Fp.Insts.CoreOpsArithMulFpFp
  coreopsarithNegInst := field.Fp.Insts.CoreOpsArithNegFp
  zeroizeDefaultIsZeroesInst := field.Fp.Insts.ZeroizeDefaultIsZeroes
  reduce := field.Fp.Insts.Moulin_coreFieldScalar.reduce
  residue := field.Fp.Insts.Moulin_coreFieldScalar.residue
  dot := field.Fp.Insts.Moulin_coreFieldScalar.dot
  value := field.Fp.Insts.Moulin_coreFieldScalar.value
  small := field.Fp.Insts.Moulin_coreFieldScalar.small
  inv := field.Fp.Insts.Moulin_coreFieldScalar.inv
}

/-- Trait implementation: [moulin_core::field::{impl moulin_core::field::Extended<moulin_core::field::F4> for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.Moulin_coreFieldExtendedF4 : field.Extended field.Fp
  field.F4 := {
  ScalarInst := field.Fp.Insts.Moulin_coreFieldScalar
  ElementInst := field.F4.Insts.Moulin_coreFieldElementFp
}

/-- Trait implementation: [moulin_core::field::{impl core::marker::StructuralPartialEq for moulin_core::field::Fq}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fq.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.Fq := {
}

/-- [moulin_core::field::_]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field._ : Result Unit := do
  let i ← field.Q % 4#u32
  massert (i = 1#u32)
  let i1 ← field.P
  let i2 ← i1 % 4#u64
  massert (i2 = 1#u64)

/-- [moulin_core::field::{moulin_core::field::Fq}::value]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fq.value (self : field.Fq) : Result Std.U32 := do
  ok self

/-- Trait implementation: [moulin_core::field::{impl core::marker::StructuralPartialEq for moulin_core::field::Fp}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.Fp.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.Fp := {
}

/-- [moulin_core::field::{moulin_core::field::Fp}::residue]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.residue (x : Std.U64) : Result field.Fp := do
  ok x

/-- [moulin_core::field::{moulin_core::field::Fp}::value]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.value (self : field.Fp) : Result Std.U64 := do
  ok self

/-- [moulin_core::field::{moulin_core::field::Fp}::centred]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.centred (self : field.Fp) : Result Std.I64 := do
  let i ← field.P
  let i1 ← i / 2#u64
  let i2 ← lift (core.num.U64.wrapping_sub i1 self)
  let i3 ← field.P
  let i4 ← field.if_negative i2 i3
  let i5 ← lift (core.num.U64.wrapping_sub self i4)
  ok (UScalar.hcast .I64 i5)

/-- [moulin_core::field::TWOS]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.TWOS : Std.U32 := 17#u32

/-- [moulin_core::field::ODD]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.ODD : Std.U64 := 125706255#u64

/-- [moulin_core::field::HALF]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.HALF : Result Std.U64 := do let i ← field.ODD - 1#u64
                                                         i / 2#u64

/-- [moulin_core::field::HALF_TOP]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.HALF_TOP : Std.U32 := 25#u32

/-- [moulin_core::field::SLOTS]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.SLOTS : Result Std.Usize := do
  let i ← field.TWOS + 1#u32
  1#usize <<< i

/-- [moulin_core::field::slot_of]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.slot_of (t : Std.U64) : Result Std.Usize := do
  let i ← lift (core.num.U64.wrapping_mul t 11400714819323198485#u64)
  let i1 ← 64#u32 - field.TWOS
  let i2 ← i1 - 1#u32
  let i3 ← i >>> i2
  ok (UScalar.cast .Usize i3)

/-- [moulin_core::field::probe]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.probe_loop.body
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

/-- [moulin_core::field::probe]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.probe_loop
  (table : Slice (Std.U64 × Std.U64)) (t : Std.U64) (slot : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun slot1 => field.probe_loop.body table t slot1)
    slot

/-- [moulin_core::field::probe]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.probe
  (table : Slice (Std.U64 × Std.U64)) (t : Std.U64) : Result Std.Usize := do
  let slot ← field.slot_of t
  field.probe_loop table t slot

/-- [moulin_core::field::place]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.place
  (table : Slice (Std.U64 × Std.U64)) (t : field.Fp) (c : field.Fp) :
  Result (Slice (Std.U64 × Std.U64))
  := do
  let slot ← field.probe table t
  Slice.update table slot (t, c)

/-- [moulin_core::field::inverse_root_table]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.inverse_root_table_loop.body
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

/-- [moulin_core::field::inverse_root_table]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.inverse_root_table_loop
  (g : field.Fp) (table : alloc.vec.Vec (Std.U64 × Std.U64))
  (g_inverse : field.Fp) (t : field.Fp) (c : field.Fp) (k : Std.Usize) :
  Result (alloc.vec.Vec (Std.U64 × Std.U64))
  := do
  loop
    (fun (table1, t1, c1, k1) => field.inverse_root_table_loop.body g g_inverse
      table1 t1 c1 k1)
    (table, t, c, k)

/-- [moulin_core::field::inverse_root_table]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.inverse_root_table : Result (alloc.vec.Vec (Std.U64 × Std.U64)) := do
  let g ← field.Fp.pow 7#u64 field.ODD
  let i ← field.SLOTS
  let table ←
    alloc.vec.from_elem (BuiltinClone (Std.U64 × Std.U64)) (0#u64, 0#u64) i
  let g_inverse ← field.Fp.inv g
  field.inverse_root_table_loop g table g_inverse field.Fp.ONE field.Fp.ONE
    0#usize

/-- [moulin_core::field::half_powers]: loop body 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.half_powers_loop0_loop0.body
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

/-- [moulin_core::field::half_powers]: loop 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.half_powers_loop0_loop0
  (x : Array field.Fp 8#usize) (w : Array field.Fp 8#usize) (odd : Bool)
  (l : Std.Usize) :
  Result (Array field.Fp 8#usize)
  := do
  loop
    (fun (w1, l1) => field.half_powers_loop0_loop0.body x odd w1 l1)
    (w, l)

/-- [moulin_core::field::half_powers]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.half_powers_loop0.body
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

/-- [moulin_core::field::half_powers]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.half_powers_loop0
  (x : Array field.Fp 8#usize) (w : Array field.Fp 8#usize) (bit : Std.U32) :
  Result (Array field.Fp 8#usize)
  := do
  loop
    (fun (w1, bit1) => field.half_powers_loop0.body x w1 bit1)
    (w, bit)

/-- [moulin_core::field::half_powers]:
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.half_powers
  (x : Array field.Fp 8#usize) : Result (Array field.Fp 8#usize) := do
  field.half_powers_loop0 x x field.HALF_TOP

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_root_from]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.inverse_root_from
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

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_root]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.inverse_root (self : field.Fp) : Result (Option field.Fp) := do
  let i ← field.HALF
  let f ← field.Fp.pow self i
  field.Fp.inverse_root_from self f

/-- [moulin_core::field::or_zero]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.or_zero (x : Option field.Fp) : Result field.Fp := do
  match x with
  | none => ok field.Fp.ZERO
  | some x1 => ok x1

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_roots]: loop body 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fp.inverse_roots_loop0_loop0.body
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

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_roots]: loop 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fp.inverse_roots_loop0_loop0
  (roots : alloc.vec.Vec field.Fp) (x : Array field.Fp 8#usize)
  (w : Array field.Fp 8#usize) (l : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (roots1, l1) => field.Fp.inverse_roots_loop0_loop0.body x w roots1 l1)
    (roots, l)

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_roots]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fp.inverse_roots_loop0.body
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

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_roots]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fp.inverse_roots_loop0
  (values : Slice field.Fp) (roots : alloc.vec.Vec field.Fp)
  (whole : Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec field.Fp) × Std.Usize)
  := do
  loop
    (fun (roots1, i1) => field.Fp.inverse_roots_loop0.body values whole roots1
      i1)
    (roots, i)

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_roots]: loop body 2:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.Fp.inverse_roots_loop1.body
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

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_roots]: loop 2:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.Fp.inverse_roots_loop1
  (values : Slice field.Fp) (roots : alloc.vec.Vec field.Fp) (i : Std.Usize) :
  Result (alloc.vec.Vec field.Fp)
  := do
  loop
    (fun (roots1, i1) => field.Fp.inverse_roots_loop1.body values roots1 i1)
    (roots, i)

/-- [moulin_core::field::{moulin_core::field::Fp}::inverse_roots]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.Fp.inverse_roots
  (values : Slice field.Fp) : Result (alloc.vec.Vec field.Fp) := do
  let i := Slice.len values
  let roots := alloc.vec.Vec.with_capacity field.Fp i
  let i1 := Slice.len values
  let i2 ← i1 / 8#usize
  let whole ← i2 * 8#usize
  let (roots1, i3) ← field.Fp.inverse_roots_loop0 values roots whole 0#usize
  field.Fp.inverse_roots_loop1 values roots1 i3

/-- Trait implementation: [moulin_core::field::{impl core::marker::StructuralPartialEq for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.F4 := {
}

/-- [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::F4}::assert_fields_are_eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.F4) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::F4}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F4.Insts.CoreCmpEq : core.cmp.Eq field.F4 := {
  partialEqInst := field.F4.Insts.CoreCmpPartialEqF4
  assert_fields_are_eq := field.F4.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::field::{moulin_core::field::F4}::scale]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F4.scale (self : field.F4) (x : field.Fp) : Result field.F4 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f x
  let f2 ← Array.index_usize self 1#usize
  let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 x
  let f4 ← Array.index_usize self 2#usize
  let f5 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 x
  let f6 ← Array.index_usize self 3#usize
  let f7 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 x
  ok (Array.make 4#usize [ f1, f3, f5, f7 ])

/-- Trait implementation: [moulin_core::field::{impl core::marker::StructuralPartialEq for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.F8 := {
}

/-- [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::F8}::assert_fields_are_eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F8.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.F8) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::F8}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F8.Insts.CoreCmpEq : core.cmp.Eq field.F8 := {
  partialEqInst := field.F8.Insts.CoreCmpPartialEqF8
  assert_fields_are_eq := field.F8.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_core::field::BLOCK]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.field.BLOCK : Std.Usize := 256#usize

/-- [moulin_core::field::dots_of]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.dots_of_loop.body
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

/-- [moulin_core::field::dots_of]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.dots_of_loop
  {F : Type} (ScalarInst : field.Scalar F) (rows : Slice F) (block : Slice F)
  (degree : Std.Usize) (dots : secret.Secret (alloc.vec.Vec F)) (c : Std.Usize)
  :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  loop
    (fun (dots1, c1) => field.dots_of_loop.body ScalarInst rows block degree
      dots1 c1)
    (dots, c)

/-- [moulin_core::field::dots_of]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.dots_of
  {F : Type} (ScalarInst : field.Scalar F) (rows : Slice F) (block : Slice F)
  (degree : Std.Usize) :
  Result (secret.Secret (alloc.vec.Vec F))
  := do
  let v := alloc.vec.Vec.with_capacity F degree
  let dots ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ScalarInst.zeroizeDefaultIsZeroesInst) v
  field.dots_of_loop ScalarInst rows block degree dots 0#usize

/-- [moulin_core::field::weigh_blocks]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.weigh_blocks_loop.body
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
        (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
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

/-- [moulin_core::field::weigh_blocks]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.weigh_blocks_loop
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (powers : Slice W) (rows : Slice F) (vector : Slice F)
  (sum : W) (before : W) (start : Std.Usize) :
  Result (W × W)
  := do
  loop
    (fun (sum1, before1, start1) => field.weigh_blocks_loop.body ScalarInst
      ElementInst powers rows vector sum1 before1 start1)
    (sum, before, start)

/-- [moulin_core::field::weigh_blocks]:
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.weigh_blocks
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (powers : Slice W) (rows : Slice F) (vector : Slice F)
  (sum : W) (before : W) :
  Result (W × W)
  := do
  field.weigh_blocks_loop ScalarInst ElementInst powers rows vector sum before
    0#usize

/-- [moulin_core::field::rows_of]: loop body 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.rows_of_loop0_loop0.body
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

/-- [moulin_core::field::rows_of]: loop 1:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.rows_of_loop0_loop0
  {F : Type} {W : Type} (ElementInst : field.Element W F) (powers : Slice W)
  (rows : alloc.vec.Vec F) (c : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (rows1, k1) => field.rows_of_loop0_loop0.body ElementInst powers c
      rows1 k1)
    (rows, k)

/-- [moulin_core::field::rows_of]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.rows_of_loop0.body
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

/-- [moulin_core::field::rows_of]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.rows_of_loop0
  {F : Type} {W : Type} (ElementInst : field.Element W F) (powers : Slice W)
  (rows : alloc.vec.Vec F) (c : Std.Usize) :
  Result (alloc.vec.Vec F)
  := do
  loop
    (fun (rows1, c1) => field.rows_of_loop0.body ElementInst powers rows1 c1)
    (rows, c)

/-- [moulin_core::field::rows_of]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.rows_of
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (powers : Slice W) :
  Result (alloc.vec.Vec F)
  := do
  let i ← ElementInst.DEGREE
  let i1 ← i * field.BLOCK
  let rows := alloc.vec.Vec.with_capacity F i1
  field.rows_of_loop0 ElementInst powers rows 0#usize

/-- [moulin_core::field::powers_of]: loop body 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop_body]
def _root_.moulin_core.field.powers_of_loop.body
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

/-- [moulin_core::field::powers_of]: loop 0:
    Source: 'moulin/core/src/field.rs' -/
@[rust_loop]
def _root_.moulin_core.field.powers_of_loop
  {W : Type} (coreopsarithMulInst : core.ops.arith.Mul W W W) (r : W)
  (powers : alloc.vec.Vec W) (k : Std.Usize) :
  Result (alloc.vec.Vec W)
  := do
  loop
    (fun (powers1, k1) => field.powers_of_loop.body coreopsarithMulInst r
      powers1 k1)
    (powers, k)

/-- [moulin_core::field::powers_of]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.powers_of
  {W : Type} (coremarkerCopyInst : core.marker.Copy W) (coreopsarithMulInst :
  core.ops.arith.Mul W W W) (r : W) :
  Result (alloc.vec.Vec W)
  := do
  let powers := alloc.vec.Vec.with_capacity W field.BLOCK
  let powers1 ← alloc.vec.Vec.push powers r
  field.powers_of_loop coreopsarithMulInst r powers1 1#usize

/-- [moulin_core::field::weigh]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.weigh
  {F : Type} {W : Type} (ScalarInst : field.Scalar F) (ElementInst :
  field.Element W F) (r : W) (first : Slice F) (last : Slice F) :
  Result W
  := do
  let v ←
    field.powers_of ElementInst.coremarkerCopyInst
      ElementInst.coreopsarithMulInst r
  let powers ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ElementInst.zeroizeDefaultIsZeroesInst) v
  let v1 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ElementInst.zeroizeDefaultIsZeroesInst) powers
  let s := alloc.vec.Vec.deref v1
  let v2 ← field.rows_of ScalarInst ElementInst s
  let rows ←
    secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ScalarInst.zeroizeDefaultIsZeroesInst) v2
  let v3 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ElementInst.zeroizeDefaultIsZeroesInst) powers
  let s1 := alloc.vec.Vec.deref v3
  let v4 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ScalarInst.zeroizeDefaultIsZeroesInst) rows
  let s2 := alloc.vec.Vec.deref v4
  let t ← ElementInst.zero
  let t1 ← ElementInst.one
  let (sum, before) ←
    field.weigh_blocks ScalarInst ElementInst s1 s2 first t t1
  let v5 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ElementInst.zeroizeDefaultIsZeroesInst) powers
  let s3 := alloc.vec.Vec.deref v5
  let v6 ←
    secret.Secret.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ScalarInst.zeroizeDefaultIsZeroesInst) rows
  let s4 := alloc.vec.Vec.deref v6
  let (t2, _) ← field.weigh_blocks ScalarInst ElementInst s3 s4 last sum before
  ok t2

/-- [moulin_core::field::{impl core::clone::Clone for moulin_core::field::F3}::clone]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreCloneClone.clone
  (self : field.F3) : Result field.F3 := do
  ok self

/-- Trait implementation: [moulin_core::field::{impl core::clone::Clone for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreCloneClone : core.clone.Clone field.F3 := {
  clone := field.F3.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_core::field::{impl core::marker::Copy for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreMarkerCopy : core.marker.Copy field.F3 := {
  cloneInst := field.F3.Insts.CoreCloneClone
}

/-- [moulin_core::field::{impl core::default::Default for moulin_core::field::F3}::default]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreDefaultDefault.default : Result field.F3 := do
  let a ←
    core.default.DefaultArray.default 3#usize field.Fp.Insts.CoreDefaultDefault
  ok a

/-- Trait implementation: [moulin_core::field::{impl core::default::Default for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreDefaultDefault : core.default.Default field.F3 := {
  default := field.F3.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [moulin_core::field::{impl core::marker::StructuralPartialEq for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.F3 := {
}

/-- [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::F3> for moulin_core::field::F3}::eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreCmpPartialEqF3.eq
  (self : field.F3) (other : field.F3) : Result Bool := do
  core.array.equality.PartialEqArray.eq field.Fp.Insts.CoreCmpPartialEqFp self
    other

/-- Trait implementation: [moulin_core::field::{impl core::cmp::PartialEq<moulin_core::field::F3> for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
impl_def field.F3.Insts.CoreCmpPartialEqF3 : core.cmp.PartialEq field.F3
  field.F3 := {
  eq := field.F3.Insts.CoreCmpPartialEqF3.eq
  ne := core.cmp.PartialEq.ne.trait_default field.F3.Insts.CoreCmpPartialEqF3
}

/-- [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::F3}::assert_fields_are_eq]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.F3) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_core::field::{impl core::cmp::Eq for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreCmpEq : core.cmp.Eq field.F3 := {
  partialEqInst := field.F3.Insts.CoreCmpPartialEqF3
  assert_fields_are_eq := field.F3.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [moulin_core::field::{impl zeroize::DefaultIsZeroes for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.F3
  := {
  coremarkerCopyInst := field.F3.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.F3.Insts.CoreDefaultDefault
}

/-- [moulin_core::field::{moulin_core::field::F3}::ZERO]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F3.ZERO : field.F3 := let a := Array.repeat 3#usize field.Fp.ZERO
                                                   a

/-- [moulin_core::field::{moulin_core::field::F3}::of]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.of (x : field.Fp) : Result field.F3 := do
  ok (Array.make 3#usize [ x, field.Fp.ZERO, field.Fp.ZERO ])

/-- [moulin_core::field::{moulin_core::field::F3}::ONE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F3.ONE : Result field.F3 := field.F3.of field.Fp.ONE

/-- [moulin_core::field::{moulin_core::field::F3}::Y]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F3.Y : field.F3 :=
  Array.make 3#usize [ field.Fp.ZERO, field.Fp.ONE, field.Fp.ZERO ]

/-- [moulin_core::field::{moulin_core::field::F3}::at]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.at
  (values : Slice field.Fp) (i : Std.Usize) : Result field.F3 := do
  let i1 ← 3#usize * i
  let f ← Slice.index_usize values i1
  let i2 ← 3#usize * i
  let i3 ← i2 + 1#usize
  let f1 ← Slice.index_usize values i3
  let i4 ← 3#usize * i
  let i5 ← i4 + 2#usize
  let f2 ← Slice.index_usize values i5
  ok (Array.make 3#usize [ f, f1, f2 ])

/-- [moulin_core::field::{moulin_core::field::F3}::scale]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.scale (self : field.F3) (x : field.Fp) : Result field.F3 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f x
  let f2 ← Array.index_usize self 1#usize
  let f3 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f2 x
  let f4 ← Array.index_usize self 2#usize
  let f5 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f4 x
  ok (Array.make 3#usize [ f1, f3, f5 ])

/-- [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::F3, moulin_core::field::F3> for moulin_core::field::F3}::add]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreOpsArithAddF3F3.add
  (self : field.F3) (o : field.F3) : Result field.F3 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize o 0#usize
  let f2 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize o 1#usize
  let f5 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize o 2#usize
  let f8 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f6 f7
  ok (Array.make 3#usize [ f2, f5, f8 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Add<moulin_core::field::F3, moulin_core::field::F3> for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreOpsArithAddF3F3 : core.ops.arith.Add field.F3 field.F3
  field.F3 := {
  add := field.F3.Insts.CoreOpsArithAddF3F3.add
}

/-- [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::F3, moulin_core::field::F3> for moulin_core::field::F3}::sub]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreOpsArithSubF3F3.sub
  (self : field.F3) (o : field.F3) : Result field.F3 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize o 0#usize
  let f2 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize o 1#usize
  let f5 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize o 2#usize
  let f8 ← field.Fp.Insts.CoreOpsArithSubFpFp.sub f6 f7
  ok (Array.make 3#usize [ f2, f5, f8 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Sub<moulin_core::field::F3, moulin_core::field::F3> for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreOpsArithSubF3F3 : core.ops.arith.Sub field.F3 field.F3
  field.F3 := {
  sub := field.F3.Insts.CoreOpsArithSubF3F3.sub
}

/-- [moulin_core::field::{impl core::ops::arith::Neg<moulin_core::field::F3> for moulin_core::field::F3}::neg]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreOpsArithNegF3.neg
  (self : field.F3) : Result field.F3 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← field.Fp.Insts.CoreOpsArithNegFp.neg f
  let f2 ← Array.index_usize self 1#usize
  let f3 ← field.Fp.Insts.CoreOpsArithNegFp.neg f2
  let f4 ← Array.index_usize self 2#usize
  let f5 ← field.Fp.Insts.CoreOpsArithNegFp.neg f4
  ok (Array.make 3#usize [ f1, f3, f5 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Neg<moulin_core::field::F3> for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreOpsArithNegF3 : core.ops.arith.Neg field.F3 field.F3
  := {
  neg := field.F3.Insts.CoreOpsArithNegF3.neg
}

/-- [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F3, moulin_core::field::F3> for moulin_core::field::F3}::mul]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.CoreOpsArithMulF3F3.mul
  (self : field.F3) (o : field.F3) : Result field.F3 := do
  let f ← Array.index_usize self 0#usize
  let f1 ← Array.index_usize o 0#usize
  let f2 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
  let f3 ← Array.index_usize self 1#usize
  let f4 ← Array.index_usize o 2#usize
  let f5 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f3 f4
  let f6 ← Array.index_usize self 2#usize
  let f7 ← Array.index_usize o 1#usize
  let f8 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f6 f7
  let f9 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f5 f8
  let f10 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul 7#u64 f9
  let f11 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f2 f10
  let f12 ← Array.index_usize self 0#usize
  let f13 ← Array.index_usize o 1#usize
  let f14 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f12 f13
  let f15 ← Array.index_usize self 1#usize
  let f16 ← Array.index_usize o 0#usize
  let f17 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f15 f16
  let f18 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f14 f17
  let f19 ← Array.index_usize self 2#usize
  let f20 ← Array.index_usize o 2#usize
  let f21 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f19 f20
  let f22 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul 7#u64 f21
  let f23 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f18 f22
  let f24 ← Array.index_usize self 0#usize
  let f25 ← Array.index_usize o 2#usize
  let f26 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f24 f25
  let f27 ← Array.index_usize self 1#usize
  let f28 ← Array.index_usize o 1#usize
  let f29 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f27 f28
  let f30 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f26 f29
  let f31 ← Array.index_usize self 2#usize
  let f32 ← Array.index_usize o 0#usize
  let f33 ← field.Fp.Insts.CoreOpsArithMulFpFp.mul f31 f32
  let f34 ← field.Fp.Insts.CoreOpsArithAddFpFp.add f30 f33
  ok (Array.make 3#usize [ f11, f23, f34 ])

/-- Trait implementation: [moulin_core::field::{impl core::ops::arith::Mul<moulin_core::field::F3, moulin_core::field::F3> for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.CoreOpsArithMulF3F3 : core.ops.arith.Mul field.F3 field.F3
  field.F3 := {
  mul := field.F3.Insts.CoreOpsArithMulF3F3.mul
}

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F3}::values]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.Moulin_coreFieldElementFp.values
  (self : field.F3) : Result (Slice field.Fp) := do
  ok (Array.to_slice self)

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F3}::value]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.Moulin_coreFieldElementFp.value
  (self : field.F3) (c : Std.Usize) : Result field.Fp := do
  Array.index_usize self c

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F3}::read]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.Moulin_coreFieldElementFp.read
  (values : Slice field.Fp) (i : Std.Usize) : Result field.F3 := do
  field.F3.at values i

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F3}::one]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.Moulin_coreFieldElementFp.one : Result field.F3 := do
  field.F3.ONE

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F3}::zero]:
    Source: 'moulin/core/src/field.rs' -/
def _root_.moulin_core.field.F3.Insts.Moulin_coreFieldElementFp.zero : Result field.F3 := do
  ok field.F3.ZERO

/-- [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F3}::DEGREE]
    Source: 'moulin/core/src/field.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.field.F3.Insts.Moulin_coreFieldElementFp.DEGREE : Std.Usize := 3#usize

/-- Trait implementation: [moulin_core::field::{impl moulin_core::field::Element<moulin_core::field::Fp> for moulin_core::field::F3}]
    Source: 'moulin/core/src/field.rs' -/
@[reducible]
def _root_.moulin_core.field.F3.Insts.Moulin_coreFieldElementFp : field.Element field.F3 field.Fp
  := {
  DEGREE := ok field.F3.Insts.Moulin_coreFieldElementFp.DEGREE
  coremarkerCopyInst := field.F3.Insts.CoreMarkerCopy
  corecmpPartialEqInst := field.F3.Insts.CoreCmpPartialEqF3
  coreopsarithAddInst := field.F3.Insts.CoreOpsArithAddF3F3
  coreopsarithSubInst := field.F3.Insts.CoreOpsArithSubF3F3
  coreopsarithMulInst := field.F3.Insts.CoreOpsArithMulF3F3
  zeroizeDefaultIsZeroesInst := field.F3.Insts.ZeroizeDefaultIsZeroes
  zero := field.F3.Insts.Moulin_coreFieldElementFp.zero
  one := field.F3.Insts.Moulin_coreFieldElementFp.one
  read := field.F3.Insts.Moulin_coreFieldElementFp.read
  value := field.F3.Insts.Moulin_coreFieldElementFp.value
  values := field.F3.Insts.Moulin_coreFieldElementFp.values
}

end moulin_core
