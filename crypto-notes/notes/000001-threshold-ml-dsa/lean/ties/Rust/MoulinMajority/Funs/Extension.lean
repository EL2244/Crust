-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::of]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.of
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (x : F) :
  Result (extension.Ext F N)
  := do
  let t ← moulin_corefieldScalarInst.ZERO
  let values := Array.repeat N t
  let values1 ← Array.update values 0#usize x
  ok values1

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::ZERO]
    Source: 'moulin/majority/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.extension.Ext.ZERO {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) : Result (extension.Ext F N) := do
  let t ← moulin_corefieldScalarInst.ZERO
  extension.Ext.of N moulin_corefieldScalarInst t

/-- [moulin_majority::extension::{impl core::default::Default for moulin_majority::extension::Ext<F, N>}::default]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.CoreDefaultDefault.default
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) :
  Result (extension.Ext F N)
  := do
  extension.Ext.ZERO N moulin_corefieldScalarInst

/-- Trait implementation: [moulin_majority::extension::{impl core::default::Default for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreDefaultDefault {F : Type} (N : Std.Usize)
  (moulin_corefieldScalarInst : moulin_core.field.Scalar F) :
  core.default.Default (extension.Ext F N) := {
  default := extension.Ext.Insts.CoreDefaultDefault.default N
    moulin_corefieldScalarInst
}

/-- [moulin_majority::extension::{impl core::clone::Clone for moulin_majority::extension::Ext<F, N>}::clone]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.CoreCloneClone.clone
  {F : Type} {N : Std.Usize} (corecloneCloneInst : core.clone.Clone F)
  (self : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  let a ← core.array.CloneArray.clone corecloneCloneInst self
  ok a

/-- Trait implementation: [moulin_majority::extension::{impl core::clone::Clone for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreCloneClone {F : Type} (N : Std.Usize)
  (corecloneCloneInst : core.clone.Clone F) : core.clone.Clone (extension.Ext F
  N) := {
  clone := extension.Ext.Insts.CoreCloneClone.clone corecloneCloneInst
}

/-- Trait implementation: [moulin_majority::extension::{impl core::marker::Copy for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreMarkerCopy {F : Type} (N : Std.Usize)
  (coremarkerCopyInst : core.marker.Copy F) : core.marker.Copy (extension.Ext F
  N) := {
  cloneInst := extension.Ext.Insts.CoreCloneClone N
    coremarkerCopyInst.cloneInst
}

/-- Trait implementation: [moulin_majority::extension::{impl zeroize::DefaultIsZeroes for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.ZeroizeDefaultIsZeroes {F : Type} (N : Std.Usize)
  (moulin_corefieldScalarInst : moulin_core.field.Scalar F) :
  zeroize.DefaultIsZeroes (extension.Ext F N) := {
  coremarkerCopyInst := extension.Ext.Insts.CoreMarkerCopy N
    moulin_corefieldScalarInst.coremarkerCopyInst
  coredefaultDefaultInst := extension.Ext.Insts.CoreDefaultDefault N
    moulin_corefieldScalarInst
}

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::under]: loop body 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.under_loop.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (matrix : Array (Array F N) N)
  (iter : core.ops.range.Range Std.Usize) (self : extension.Ext F N)
  (product : Array F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext F N) ×
    (Array F N)) (Array F N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some c =>
    let a ← Array.index_usize matrix c
    let s ← lift (Array.to_slice a)
    let s1 ← lift (Array.to_slice self)
    let t ← moulin_corefieldScalarInst.dot s s1
    let a1 ← Array.update product c t
    ok (cont (iter1, self, a1))

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::under]: loop 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.under_loop
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (matrix : Array (Array F N) N)
  (product : Array F N) :
  Result (Array F N)
  := do
  loop
    (fun (iter1, self1, product1) => extension.Ext.under_loop.body
      moulin_corefieldScalarInst matrix iter1 self1 product1)
    (iter, self, product)

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::under]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.under
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N)
  (matrix : Array (Array F N) N) :
  Result (extension.Ext F N)
  := do
  let t ← moulin_corefieldScalarInst.ZERO
  let product := Array.repeat N t
  let product1 ←
    extension.Ext.under_loop moulin_corefieldScalarInst
      { start := 0#usize, «end» := N } self matrix product
  ok product1

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::matrix]: loop body 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.matrix_loop.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (w : F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (matrix : Array (Array F N) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext F N) ×
    (Array (Array F N) N)) (Array (Array F N) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done matrix)
  | some n =>
    let c ← n / N
    let s ← n % N
    let t ←
      if s <= c
      then do
           let i ← c - s
           Array.index_usize self i
      else
        do
        let i ← N + c
        let i1 ← i - s
        let t1 ← Array.index_usize self i1
        moulin_corefieldScalarInst.coreopsarithMulInst.mul w t1
    let (a, index_mut_back) ← Array.index_mut_usize matrix c
    let a1 ← Array.update a s t
    let a2 := index_mut_back a1
    ok (cont (iter1, self, a2))

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::matrix]: loop 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.matrix_loop
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (matrix : Array (Array F N) N) (w : F) :
  Result (Array (Array F N) N)
  := do
  loop
    (fun (iter1, self1, matrix1) => extension.Ext.matrix_loop.body
      moulin_corefieldScalarInst w iter1 self1 matrix1)
    (iter, self, matrix)

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::matrix]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.matrix
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N) :
  Result (Array (Array F N) N)
  := do
  let t ← moulin_corefieldScalarInst.ZERO
  let a := Array.repeat N t
  let matrix := Array.repeat N a
  let i ← moulin_core.field.Fp.Insts.Moulin_coreFieldScalar.MODULUS
  let i1 ← moulin_corefieldScalarInst.MODULUS
  let i2 ← if i1 = i
           then ok 7#i64
           else ok 5#i64
  let w ← moulin_corefieldScalarInst.small i2
  let i3 ← N * N
  extension.Ext.matrix_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := i3 } self matrix w

/-- [moulin_majority::extension::{impl core::ops::arith::Mul<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::mul]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithMulExtExt.mul
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N)
  (o : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  let a ← extension.Ext.matrix moulin_corefieldScalarInst self
  extension.Ext.under moulin_corefieldScalarInst o a

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::at]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.at
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (values : Slice F) (i : Std.Usize) :
  Result (extension.Ext F N)
  := do
  let out ← extension.Ext.ZERO N moulin_corefieldScalarInst
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i1 ← N * i
  let i2 ← i + 1#usize
  let i3 ← N * i2
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice F)
      values { start := i1, «end» := i3 }
  let s2 ←
    core.slice.Slice.copy_from_slice
      moulin_corefieldScalarInst.coremarkerCopyInst s s1
  let a := to_slice_mut_back s2
  ok a

/-- [moulin_majority::extension::{impl core::cmp::PartialEq<moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::eq]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.CoreCmpPartialEqExt.eq
  {F : Type} {N : Std.Usize} (corecmpPartialEqInst : core.cmp.PartialEq F F)
  (self : extension.Ext F N) (other : extension.Ext F N) :
  Result Bool
  := do
  core.array.equality.PartialEqArray.eq corecmpPartialEqInst self other

/-- Trait implementation: [moulin_majority::extension::{impl core::cmp::PartialEq<moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
impl_def extension.Ext.Insts.CoreCmpPartialEqExt {F : Type} (N : Std.Usize)
  (corecmpPartialEqInst : core.cmp.PartialEq F F) : core.cmp.PartialEq
  (extension.Ext F N) (extension.Ext F N) := {
  eq := extension.Ext.Insts.CoreCmpPartialEqExt.eq corecmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default
    (extension.Ext.Insts.CoreCmpPartialEqExt N corecmpPartialEqInst)
}

/-- [moulin_majority::extension::{impl core::ops::arith::Sub<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::sub]: loop body 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (o : extension.Ext F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext F N) ×
    (extension.Ext F N)) (extension.Ext F N))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done self)
  | some c =>
    let t ← Array.index_usize self c
    let t1 ← Array.index_usize o c
    let t2 ← moulin_corefieldScalarInst.coreopsarithSubInst.sub t t1
    let a ← Array.update self c t2
    ok (cont (iter1, a, o))

/-- [moulin_majority::extension::{impl core::ops::arith::Sub<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::sub]: loop 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub_loop
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (o : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  loop
    (fun (iter1, self1, o1) =>
      extension.Ext.Insts.CoreOpsArithSubExtExt.sub_loop.body
      moulin_corefieldScalarInst iter1 self1 o1)
    (iter, self, o)

/-- [moulin_majority::extension::{impl core::ops::arith::Sub<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::sub]:
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt.sub
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N)
  (o : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  extension.Ext.Insts.CoreOpsArithSubExtExt.sub_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := N } self o

/-- [moulin_majority::extension::{impl core::ops::arith::Add<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::add]: loop body 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (o : extension.Ext F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext F N) ×
    (extension.Ext F N)) (extension.Ext F N))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done self)
  | some c =>
    let t ← Array.index_usize self c
    let t1 ← Array.index_usize o c
    let t2 ← moulin_corefieldScalarInst.coreopsarithAddInst.add t t1
    let a ← Array.update self c t2
    ok (cont (iter1, a, o))

/-- [moulin_majority::extension::{impl core::ops::arith::Add<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::add]: loop 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add_loop
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (o : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  loop
    (fun (iter1, self1, o1) =>
      extension.Ext.Insts.CoreOpsArithAddExtExt.add_loop.body
      moulin_corefieldScalarInst iter1 self1 o1)
    (iter, self, o)

/-- [moulin_majority::extension::{impl core::ops::arith::Add<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}::add]:
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt.add
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N)
  (o : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  extension.Ext.Insts.CoreOpsArithAddExtExt.add_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := N } self o

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::scale]: loop body 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.scale_loop.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (x : F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext F N))
    (extension.Ext F N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some c =>
    let t ← Array.index_usize self c
    let t1 ← moulin_corefieldScalarInst.coreopsarithMulInst.mul t x
    let a ← Array.update self c t1
    ok (cont (iter1, a))

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::scale]: loop 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.scale_loop
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (self : extension.Ext F N) (x : F) :
  Result (extension.Ext F N)
  := do
  loop
    (fun (iter1, self1) => extension.Ext.scale_loop.body
      moulin_corefieldScalarInst x iter1 self1)
    (iter, self)

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::scale]:
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.scale
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N) (x : F) :
  Result (extension.Ext F N)
  := do
  extension.Ext.scale_loop moulin_corefieldScalarInst
    { start := 0#usize, «end» := N } self x

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::ONE]
    Source: 'moulin/majority/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.extension.Ext.ONE {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) : Result (extension.Ext F N) := do
  let t ← moulin_corefieldScalarInst.ONE
  extension.Ext.of N moulin_corefieldScalarInst t

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::pow]: loop body 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.pow_loop.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N) (e : Std.U64)
  (iter : core.ops.range.Range Std.I32) (power : extension.Ext F N) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (extension.Ext F N))
    (extension.Ext F N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done power)
  | some back =>
    let power1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul moulin_corefieldScalarInst
        power power
    let i ← 63#i32 - back
    let i1 ← e >>> i
    let i2 ← lift (i1 &&& 1#u64)
    if i2 = 1#u64
    then
      let power2 ←
        extension.Ext.Insts.CoreOpsArithMulExtExt.mul
          moulin_corefieldScalarInst power1 self
      ok (cont (iter1, power2))
    else ok (cont (iter1, power1))

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::pow]: loop 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.pow_loop
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.I32)
  (self : extension.Ext F N) (e : Std.U64) (power : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  loop
    (fun (iter1, power1) => extension.Ext.pow_loop.body
      moulin_corefieldScalarInst self e iter1 power1)
    (iter, power)

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::pow]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.pow
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N) (e : Std.U64) :
  Result (extension.Ext F N)
  := do
  let power ← extension.Ext.ONE N moulin_corefieldScalarInst
  extension.Ext.pow_loop moulin_corefieldScalarInst
    { start := 0#i32, «end» := 64#i32 } self e power

/-- [moulin_majority::extension::{impl moulin_core::field::Element<F> for moulin_majority::extension::Ext<F, N>}::values]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement.values
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N) :
  Result (Slice F)
  := do
  ok (Array.to_slice self)

/-- [moulin_majority::extension::{impl moulin_core::field::Element<F> for moulin_majority::extension::Ext<F, N>}::value]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement.value
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N) (c : Std.Usize) :
  Result F
  := do
  Array.index_usize self c

/-- [moulin_majority::extension::{impl moulin_core::field::Element<F> for moulin_majority::extension::Ext<F, N>}::read]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement.read
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (values : Slice F) (i : Std.Usize) :
  Result (extension.Ext F N)
  := do
  extension.Ext.at N moulin_corefieldScalarInst values i

/-- [moulin_majority::extension::{impl moulin_core::field::Element<F> for moulin_majority::extension::Ext<F, N>}::one]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement.one
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) :
  Result (extension.Ext F N)
  := do
  extension.Ext.ONE N moulin_corefieldScalarInst

/-- [moulin_majority::extension::{impl moulin_core::field::Element<F> for moulin_majority::extension::Ext<F, N>}::zero]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement.zero
  {F : Type} (N : Std.Usize) (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) :
  Result (extension.Ext F N)
  := do
  extension.Ext.ZERO N moulin_corefieldScalarInst

/-- [moulin_majority::extension::{impl moulin_core::field::Element<F> for moulin_majority::extension::Ext<F, N>}::DEGREE]
    Source: 'moulin/majority/src/extension.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement.DEGREE {F : Type} (N :
  Std.Usize) (moulin_corefieldScalarInst : moulin_core.field.Scalar F)
  : Std.Usize :=
  N

/-- Trait implementation: [moulin_majority::extension::{impl core::ops::arith::Mul<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithMulExtExt {F : Type} (N : Std.Usize)
  (moulin_corefieldScalarInst : moulin_core.field.Scalar F) :
  moulin_core.core.ops.arith.Mul (extension.Ext F N) (extension.Ext F N) (extension.Ext F
  N) := {
  mul := extension.Ext.Insts.CoreOpsArithMulExtExt.mul
    moulin_corefieldScalarInst
}

/-- Trait implementation: [moulin_majority::extension::{impl core::ops::arith::Sub<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithSubExtExt {F : Type} (N : Std.Usize)
  (moulin_corefieldScalarInst : moulin_core.field.Scalar F) :
  moulin_core.core.ops.arith.Sub (extension.Ext F N) (extension.Ext F N) (extension.Ext F
  N) := {
  sub := extension.Ext.Insts.CoreOpsArithSubExtExt.sub
    moulin_corefieldScalarInst
}

/-- Trait implementation: [moulin_majority::extension::{impl core::ops::arith::Add<moulin_majority::extension::Ext<F, N>, moulin_majority::extension::Ext<F, N>> for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreOpsArithAddExtExt {F : Type} (N : Std.Usize)
  (moulin_corefieldScalarInst : moulin_core.field.Scalar F) :
  moulin_core.core.ops.arith.Add (extension.Ext F N) (extension.Ext F N) (extension.Ext F
  N) := {
  add := extension.Ext.Insts.CoreOpsArithAddExtExt.add
    moulin_corefieldScalarInst
}

/-- Trait implementation: [moulin_majority::extension::{impl moulin_core::field::Element<F> for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.Moulin_coreFieldElement {F : Type} (N : Std.Usize)
  (moulin_corefieldScalarInst : moulin_core.field.Scalar F) :
  moulin_core.field.Element (extension.Ext F N) F := {
  DEGREE := ok (extension.Ext.Insts.Moulin_coreFieldElement.DEGREE N
    moulin_corefieldScalarInst)
  coremarkerCopyInst := extension.Ext.Insts.CoreMarkerCopy N
    moulin_corefieldScalarInst.coremarkerCopyInst
  corecmpPartialEqInst := extension.Ext.Insts.CoreCmpPartialEqExt N
    moulin_corefieldScalarInst.corecmpPartialEqInst
  coreopsarithAddInst := extension.Ext.Insts.CoreOpsArithAddExtExt N
    moulin_corefieldScalarInst
  coreopsarithSubInst := extension.Ext.Insts.CoreOpsArithSubExtExt N
    moulin_corefieldScalarInst
  coreopsarithMulInst := extension.Ext.Insts.CoreOpsArithMulExtExt N
    moulin_corefieldScalarInst
  zeroizeDefaultIsZeroesInst := extension.Ext.Insts.ZeroizeDefaultIsZeroes N
    moulin_corefieldScalarInst
  zero := extension.Ext.Insts.Moulin_coreFieldElement.zero N
    moulin_corefieldScalarInst
  one := extension.Ext.Insts.Moulin_coreFieldElement.one N
    moulin_corefieldScalarInst
  read := extension.Ext.Insts.Moulin_coreFieldElement.read N
    moulin_corefieldScalarInst
  value := extension.Ext.Insts.Moulin_coreFieldElement.value
    moulin_corefieldScalarInst
  values := extension.Ext.Insts.Moulin_coreFieldElement.values
    moulin_corefieldScalarInst
}

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::inv]: loop body 1:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.inv_loop0_loop0.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (step : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (other : extension.Ext F N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (extension.Ext F N))
    (extension.Ext F N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done other)
  | some c =>
    let i ← c / step
    let i1 ← i % 2#usize
    if i1 = 1#usize
    then
      let t ← Array.index_usize other c
      let t1 ← moulin_corefieldScalarInst.coreopsarithNegInst.neg t
      let a ← Array.update other c t1
      ok (cont (iter1, a))
    else ok (cont (iter1, other))

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::inv]: loop 1:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.inv_loop0_loop0
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (iter : core.ops.range.Range Std.Usize)
  (step : Std.Usize) (other : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  loop
    (fun (iter1, other1) => extension.Ext.inv_loop0_loop0.body
      moulin_corefieldScalarInst step iter1 other1)
    (iter, other)

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::inv]: loop body 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.extension.Ext.inv_loop0.body
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (above : extension.Ext F N)
  (left : extension.Ext F N) (step : Std.Usize) :
  Result (ControlFlow ((extension.Ext F N) × (extension.Ext F N) × Std.Usize)
    ((extension.Ext F N) × (extension.Ext F N)))
  := do
  if step < N
  then
    let other ←
      extension.Ext.inv_loop0_loop0 moulin_corefieldScalarInst
        { start := 0#usize, «end» := N } step left
    let above1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul moulin_corefieldScalarInst
        above other
    let left1 ←
      extension.Ext.Insts.CoreOpsArithMulExtExt.mul moulin_corefieldScalarInst
        left other
    let step1 ← step * 2#usize
    ok (cont (above1, left1, step1))
  else ok (done (above, left))

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::inv]: loop 0:
    Source: 'moulin/majority/src/extension.rs' -/
@[rust_loop]
def _root_.moulin_majority.extension.Ext.inv_loop0
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (above : extension.Ext F N)
  (left : extension.Ext F N) (step : Std.Usize) :
  Result ((extension.Ext F N) × (extension.Ext F N))
  := do
  loop
    (fun (above1, left1, step1) => extension.Ext.inv_loop0.body
      moulin_corefieldScalarInst above1 left1 step1)
    (above, left, step)

/-- [moulin_majority::extension::{moulin_majority::extension::Ext<F, N>}::inv]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.inv
  {F : Type} {N : Std.Usize} (moulin_corefieldScalarInst :
  moulin_core.field.Scalar F) (self : extension.Ext F N) :
  Result (extension.Ext F N)
  := do
  let above ← extension.Ext.ONE N moulin_corefieldScalarInst
  let (above1, left) ←
    extension.Ext.inv_loop0 moulin_corefieldScalarInst above self 1#usize
  let t ← Array.index_usize left 0#usize
  let t1 ← moulin_corefieldScalarInst.inv t
  extension.Ext.scale moulin_corefieldScalarInst above1 t1

/-- Trait implementation: [moulin_majority::extension::{impl core::marker::StructuralPartialEq for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreMarkerStructuralPartialEq {F : Type} (N :
  Std.Usize) (corecmpPartialEqInst : core.cmp.PartialEq F F) :
  core.marker.StructuralPartialEq (extension.Ext F N) := {
}

/-- [moulin_majority::extension::{impl core::cmp::Eq for moulin_majority::extension::Ext<F, N>}::assert_fields_are_eq]:
    Source: 'moulin/majority/src/extension.rs' -/
def _root_.moulin_majority.extension.Ext.Insts.CoreCmpEq.assert_fields_are_eq
  {F : Type} {N : Std.Usize} (corecmpEqInst : core.cmp.Eq F)
  (self : extension.Ext F N) :
  Result Unit
  := do
  ok ()

/-- Trait implementation: [moulin_majority::extension::{impl core::cmp::Eq for moulin_majority::extension::Ext<F, N>}]
    Source: 'moulin/majority/src/extension.rs' -/
@[reducible]
def _root_.moulin_majority.extension.Ext.Insts.CoreCmpEq {F : Type} (N : Std.Usize) (corecmpEqInst :
  core.cmp.Eq F) : core.cmp.Eq (extension.Ext F N) := {
  partialEqInst := extension.Ext.Insts.CoreCmpPartialEqExt N
    corecmpEqInst.partialEqInst
  assert_fields_are_eq := extension.Ext.Insts.CoreCmpEq.assert_fields_are_eq
    corecmpEqInst
}

end moulin_majority
