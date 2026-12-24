-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamples.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::field::{impl core::clone::Clone for glaze_lasting_samples::field::K}::clone]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.K.Insts.CoreCloneClone.clone (self : field.K) : Result field.K := do
  ok self

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::clone::Clone for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreCloneClone : core.clone.Clone field.K := {
  clone := field.K.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::marker::Copy for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreMarkerCopy : core.marker.Copy field.K := {
  cloneInst := field.K.Insts.CoreCloneClone
}

/-- [glaze_lasting_samples::field::{impl core::default::Default for glaze_lasting_samples::field::K}::default]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.K.Insts.CoreDefaultDefault.default : Result field.K := do
  let a ←
    core.default.DefaultArray.default 5#usize
      moulin_core.field.Fp.Insts.CoreDefaultDefault
  ok a

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::default::Default for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreDefaultDefault : core.default.Default field.K := {
  default := field.K.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::marker::StructuralPartialEq for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.K := {
}

/-- [glaze_lasting_samples::field::{impl core::cmp::PartialEq<glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::eq]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.K.Insts.CoreCmpPartialEqK.eq
  (self : field.K) (other : field.K) : Result Bool := do
  core.array.equality.PartialEqArray.eq
    moulin_core.field.Fp.Insts.CoreCmpPartialEqFp self other

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::cmp::PartialEq<glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreCmpPartialEqK : core.cmp.PartialEq field.K field.K := {
  eq := field.K.Insts.CoreCmpPartialEqK.eq
}

/-- [glaze_lasting_samples::field::{impl core::cmp::Eq for glaze_lasting_samples::field::K}::assert_fields_are_eq]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.K.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.K) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::cmp::Eq for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreCmpEq : core.cmp.Eq field.K := {
  partialEqInst := field.K.Insts.CoreCmpPartialEqK
  assert_fields_are_eq := field.K.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [glaze_lasting_samples::field::{impl zeroize::DefaultIsZeroes for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes field.K := {
  coremarkerCopyInst := field.K.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.K.Insts.CoreDefaultDefault
}

/-- [glaze_lasting_samples::field::{glaze_lasting_samples::field::K}::ZERO]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.field.K.ZERO : field.K :=
  let a := Array.repeat 5#usize moulin_core.field.Fp.ZERO
  a

/-- [glaze_lasting_samples::field::{glaze_lasting_samples::field::K}::of]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.K.of (x : moulin_core.field.Fp) : Result field.K := do
  ok
    (Array.make 5#usize [
      x, moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO,
      moulin_core.field.Fp.ZERO, moulin_core.field.Fp.ZERO
      ])

/-- [glaze_lasting_samples::field::{glaze_lasting_samples::field::K}::scale]: loop body 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.field.K.scale_loop.body
  (x : moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (out : field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K) field.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Array.index_usize out i
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul f x
    let a ← Array.update out i f1
    ok (cont (iter1, a))

/-- [glaze_lasting_samples::field::{glaze_lasting_samples::field::K}::scale]: loop 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.field.K.scale_loop
  (iter : core.ops.range.Range Std.Usize) (x : moulin_core.field.Fp)
  (out : field.K) :
  Result field.K
  := do
  loop
    (fun (iter1, out1) => field.K.scale_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::field::{glaze_lasting_samples::field::K}::scale]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.scale
  (self : field.K) (x : moulin_core.field.Fp) : Result field.K := do
  field.K.scale_loop { start := 0#usize, «end» := 5#usize } x self

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Add<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::add]: loop body 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithAddKK.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.K) (b : field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K × field.K)
    field.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let f ← Array.index_usize self i
    let f1 ← Array.index_usize b i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let a ← Array.update self i f2
    ok (cont (iter1, a, b))

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Add<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::add]: loop 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithAddKK.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.K) (b : field.K) :
  Result field.K
  := do
  loop
    (fun (iter1, self1, b1) => field.K.Insts.CoreOpsArithAddKK.add_loop.body
      iter1 self1 b1)
    (iter, self, b)

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Add<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::add]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithAddKK.add
  (self : field.K) (b : field.K) : Result field.K := do
  field.K.Insts.CoreOpsArithAddKK.add_loop
    { start := 0#usize, «end» := 5#usize } self b

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::ops::arith::Add<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithAddKK : moulin_core.core.ops.arith.Add field.K field.K
  field.K := {
  add := field.K.Insts.CoreOpsArithAddKK.add
}

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Sub<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::sub]: loop body 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithSubKK.sub_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.K) (b : field.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K × field.K)
    field.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let f ← Array.index_usize self i
    let f1 ← Array.index_usize b i
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let a ← Array.update self i f2
    ok (cont (iter1, a, b))

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Sub<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::sub]: loop 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithSubKK.sub_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.K) (b : field.K) :
  Result field.K
  := do
  loop
    (fun (iter1, self1, b1) => field.K.Insts.CoreOpsArithSubKK.sub_loop.body
      iter1 self1 b1)
    (iter, self, b)

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Sub<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::sub]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithSubKK.sub
  (self : field.K) (b : field.K) : Result field.K := do
  field.K.Insts.CoreOpsArithSubKK.sub_loop
    { start := 0#usize, «end» := 5#usize } self b

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::ops::arith::Sub<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithSubKK : moulin_core.core.ops.arith.Sub field.K field.K
  field.K := {
  sub := field.K.Insts.CoreOpsArithSubKK.sub
}

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Neg<glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::neg]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithNegK.neg (self : field.K) : Result field.K := do
  field.K.Insts.CoreOpsArithSubKK.sub field.K.ZERO self

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::ops::arith::Neg<glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithNegK : moulin_core.core.ops.arith.Neg field.K field.K := {
  neg := field.K.Insts.CoreOpsArithNegK.neg
}

/-- [glaze_lasting_samples::field::coefficient]: loop body 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.field.coefficient_loop.body
  (a : Array moulin_core.field.Fp 5#usize)
  (b : Array moulin_core.field.Fp 5#usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let f ← Array.index_usize a i
    let i1 ← e + 5#usize
    let i2 ← i1 - i
    let i3 ← i2 % 5#usize
    let f1 ← Array.index_usize b i3
    let term ← moulin_core.field.Fp.times f f1
    let term1 ← if i <= e
                then ok term
                else term <<< 1#i32
    let sum1 ← lift (core.num.U128.wrapping_add sum term1)
    ok (cont (iter1, sum1))

/-- [glaze_lasting_samples::field::coefficient]: loop 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.field.coefficient_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array moulin_core.field.Fp 5#usize)
  (b : Array moulin_core.field.Fp 5#usize) (e : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => field.coefficient_loop.body a b e iter1 sum1)
    (iter, sum)

/-- [glaze_lasting_samples::field::coefficient]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.coefficient
  (a : Array moulin_core.field.Fp 5#usize)
  (b : Array moulin_core.field.Fp 5#usize) (e : Std.Usize) :
  Result moulin_core.field.Fp
  := do
  let sum ←
    field.coefficient_loop { start := 0#usize, «end» := 5#usize } a b e 0#u128
  moulin_core.field.Fp.reduce_wide sum

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Mul<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::mul]: loop body 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithMulKK.mul_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.K) (b : field.K)
  (out : Array moulin_core.field.Fp 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.K × field.K ×
    (Array moulin_core.field.Fp 5#usize)) (Array moulin_core.field.Fp 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let f ← field.coefficient self b e
    let a ← Array.update out e f
    ok (cont (iter1, self, b, a))

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Mul<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::mul]: loop 0:
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithMulKK.mul_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.K) (b : field.K)
  (out : Array moulin_core.field.Fp 5#usize) :
  Result (Array moulin_core.field.Fp 5#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1) =>
      field.K.Insts.CoreOpsArithMulKK.mul_loop.body iter1 self1 b1 out1)
    (iter, self, b, out)

/-- [glaze_lasting_samples::field::{impl core::ops::arith::Mul<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}::mul]:
    Source: 'glaze/lasting-samples/src/field.rs' -/
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithMulKK.mul
  (self : field.K) (b : field.K) : Result field.K := do
  let out := Array.repeat 5#usize moulin_core.field.Fp.ZERO
  let out1 ←
    field.K.Insts.CoreOpsArithMulKK.mul_loop
      { start := 0#usize, «end» := 5#usize } self b out
  ok out1

/-- Trait implementation: [glaze_lasting_samples::field::{impl core::ops::arith::Mul<glaze_lasting_samples::field::K, glaze_lasting_samples::field::K> for glaze_lasting_samples::field::K}]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K.Insts.CoreOpsArithMulKK : moulin_core.core.ops.arith.Mul field.K field.K
  field.K := {
  mul := field.K.Insts.CoreOpsArithMulKK.mul
}

end glaze_lasting_samples
