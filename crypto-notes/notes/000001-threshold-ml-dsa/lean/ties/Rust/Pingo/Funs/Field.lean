-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::field::words]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.words_loop.body
  (b : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (w : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let i1 ← Array.index_usize b i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i % 8#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 8#usize
    let i7 ← Array.index_usize w i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update w i6 i8
    ok (cont (iter1, a))

/-- [pingo::field::words]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.words_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 32#usize)
  (w : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, w1) => field.words_loop.body b iter1 w1)
    (iter, w)

/-- [pingo::field::words]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.words
  (b : Array Std.U8 32#usize) : Result (Array Std.U64 4#usize) := do
  let w := Array.repeat 4#usize 0#u64
  field.words_loop { start := 0#usize, «end» := 32#usize } b w

/-- [pingo::field::sbb]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.sbb
  (a : Std.U64) (b : Std.U64) (borrow : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let i2 ← lift (UScalar.cast .U128 borrow)
  let i3 ← i1 + i2
  let t ← lift (core.num.U128.wrapping_sub i i3)
  let i4 ← lift (UScalar.cast .U64 t)
  let i5 ← t >>> 127#i32
  let i6 ← lift (UScalar.cast .U64 i5)
  ok (i4, i6)

/-- [pingo::field::P]
    Source: 'glaze/shared/src/field.rs' -/
@[global_simps, irreducible]
def _root_.pingo.field.P : Result (Array Std.U64 4#usize) := do
  let i ← core.num.U64.MAX - 18#u64
  let i1 ← core.num.U64.MAX >>> 1#i32
  ok (Array.make 4#usize [ i, core.num.U64.MAX, core.num.U64.MAX, i1 ])

/-- [pingo::field::once]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.once_loop0.body
  (x : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (less : Array Std.U64 4#usize) (borrow : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × Std.U64) ((Array Std.U64 4#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (less, borrow))
  | some i =>
    let i1 ← Array.index_usize x i
    let a ← field.P
    let i2 ← Array.index_usize a i
    let (i3, borrow1) ← field.sbb i1 i2 borrow
    let a1 ← Array.update less i i3
    ok (cont (iter1, a1, borrow1))

/-- [pingo::field::once]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.once_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize)
  (less : Array Std.U64 4#usize) (borrow : Std.U64) :
  Result ((Array Std.U64 4#usize) × Std.U64)
  := do
  loop
    (fun (iter1, less1, borrow1) => field.once_loop0.body x iter1 less1
      borrow1)
    (iter, less, borrow)

/-- [pingo::field::once]: loop body 1:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.once_loop1.body
  (x : Array Std.U64 4#usize) (less : Array Std.U64 4#usize) (keep : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize less i
    let i2 ← Array.index_usize less i
    let i3 ← Array.index_usize x i
    let i4 ← lift (i2 ^^^ i3)
    let i5 ← lift (keep &&& i4)
    let i6 ← lift (i1 ^^^ i5)
    let a ← Array.update out i i6
    ok (cont (iter1, a))

/-- [pingo::field::once]: loop 1:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.once_loop1
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize)
  (less : Array Std.U64 4#usize) (keep : Std.U64) (out : Array Std.U64 4#usize)
  :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => field.once_loop1.body x less keep iter1 out1)
    (iter, out)

/-- [pingo::field::once]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.once
  (x : Array Std.U64 4#usize) : Result (Array Std.U64 4#usize) := do
  let less := Array.repeat 4#usize 0#u64
  let (less1, borrow) ←
    field.once_loop0 { start := 0#usize, «end» := 4#usize } x less 0#u64
  let i ← core.num.U64.wrapping_neg borrow
  let keep ← core.hint.black_box i
  let out := Array.repeat 4#usize 0#u64
  field.once_loop1 { start := 0#usize, «end» := 4#usize } x less1 keep out

/-- [pingo::field::{pingo::field::Fe}::of_words]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.of_words (w : Array Std.U64 4#usize) : Result field.Fe := do
  let i ← core.num.U64.MAX >>> 1#i32
  let i1 ← Array.index_usize w 3#usize
  let i2 ← lift (i1 &&& i)
  let w1 ← Array.update w 3#usize i2
  let a ← field.once w1
  ok a

/-- [pingo::field::{pingo::field::Fe}::decode]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.decode
  (b : Array Std.U8 32#usize) : Result (Option field.Fe) := do
  let w ← field.words b
  let x ← field.Fe.of_words w
  let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 x w
  if b1
  then ok (some x)
  else ok none

/-- [pingo::field::adc]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.adc
  (a : Std.U64) (b : Std.U64) (carry : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  let i ← lift (UScalar.cast .U128 a)
  let i1 ← lift (UScalar.cast .U128 b)
  let i2 ← i + i1
  let i3 ← lift (UScalar.cast .U128 carry)
  let t ← i2 + i3
  let i4 ← lift (UScalar.cast .U64 t)
  let i5 ← t >>> 64#i32
  let i6 ← lift (UScalar.cast .U64 i5)
  ok (i4, i6)

/-- [pingo::field::{impl core::ops::arith::Add<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::add]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe) (b : field.Fe)
  (out : Array Std.U64 4#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe × field.Fe ×
    (Array Std.U64 4#usize) × Std.U64) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let (i3, carry1) ← field.adc i1 i2 carry
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a, carry1))

/-- [pingo::field::{impl core::ops::arith::Add<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::add]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe) (b : field.Fe)
  (out : Array Std.U64 4#usize) (carry : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1, carry1) =>
      field.Fe.Insts.CoreOpsArithAddFeFe.add_loop.body iter1 self1 b1 out1
      carry1)
    (iter, self, b, out, carry)

/-- [pingo::field::{impl core::ops::arith::Add<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::add]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreOpsArithAddFeFe.add
  (self : field.Fe) (b : field.Fe) : Result field.Fe := do
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    field.Fe.Insts.CoreOpsArithAddFeFe.add_loop
      { start := 0#usize, «end» := 4#usize } self b out 0#u64
  let a ← field.once out1
  ok a

/-- [pingo::field::{pingo::field::Fe}::encode]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.Fe.encode_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe × (Array
    Std.U8 32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i1, «end» := i3 }
    let i4 ← Array.index_usize self i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, self, out1))

/-- [pingo::field::{pingo::field::Fe}::encode]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.Fe.encode_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, self1, out1) => field.Fe.encode_loop.body iter1 self1 out1)
    (iter, self, out)

/-- [pingo::field::{pingo::field::Fe}::encode]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.encode (self : field.Fe) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  field.Fe.encode_loop { start := 0#usize, «end» := 4#usize } self out

/-- [pingo::field::{pingo::field::Fe}::ZERO]
    Source: 'glaze/shared/src/field.rs' -/
@[global_simps, irreducible]
def _root_.pingo.field.Fe.ZERO : field.Fe := let a := Array.repeat 4#usize 0#u64
                                             a

/-- [pingo::field::{impl core::clone::Clone for pingo::field::Fe}::clone]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreCloneClone.clone
  (self : field.Fe) : Result field.Fe := do
  ok self

/-- Trait implementation: [pingo::field::{impl core::clone::Clone for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreCloneClone : core.clone.Clone field.Fe := {
  clone := field.Fe.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::field::{impl core::marker::Copy for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreMarkerCopy : core.marker.Copy field.Fe := {
  cloneInst := field.Fe.Insts.CoreCloneClone
}

/-- [pingo::field::{impl core::default::Default for pingo::field::Fe}::default]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreDefaultDefault.default : Result field.Fe := do
  let a ← core.default.DefaultArray.default 4#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [pingo::field::{impl core::default::Default for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreDefaultDefault : core.default.Default field.Fe := {
  default := field.Fe.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [pingo::field::{impl core::marker::StructuralPartialEq for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.Fe := {
}

/-- [pingo::field::{impl core::cmp::PartialEq<pingo::field::Fe> for pingo::field::Fe}::eq]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreCmpPartialEqFe.eq
  (self : field.Fe) (other : field.Fe) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- Trait implementation: [pingo::field::{impl core::cmp::PartialEq<pingo::field::Fe> for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
impl_def field.Fe.Insts.CoreCmpPartialEqFe : core.cmp.PartialEq field.Fe
  field.Fe := {
  eq := field.Fe.Insts.CoreCmpPartialEqFe.eq
  ne := core.cmp.PartialEq.ne.trait_default field.Fe.Insts.CoreCmpPartialEqFe
}

/-- [pingo::field::{impl core::cmp::Eq for pingo::field::Fe}::assert_fields_are_eq]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Fe) : Result Unit := do
  ok ()

/-- Trait implementation: [pingo::field::{impl core::cmp::Eq for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreCmpEq : core.cmp.Eq field.Fe := {
  partialEqInst := field.Fe.Insts.CoreCmpPartialEqFe
  assert_fields_are_eq := field.Fe.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [pingo::field::raised]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.raised_loop.body
  (back : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (x : Array Std.U64 4#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × Std.U64) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let a ← field.P
    let i2 ← Array.index_usize a i
    let i3 ← lift (i2 &&& back)
    let (i4, carry1) ← field.adc i1 i3 carry
    let a1 ← Array.update x i i4
    ok (cont (iter1, a1, carry1))

/-- [pingo::field::raised]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.raised_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize)
  (back : Std.U64) (carry : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, x1, carry1) => field.raised_loop.body back iter1 x1 carry1)
    (iter, x, carry)

/-- [pingo::field::raised]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.raised
  (x : Array Std.U64 4#usize) (bit : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← core.num.U64.wrapping_neg bit
  let back ← core.hint.black_box i
  field.raised_loop { start := 0#usize, «end» := 4#usize } x back 0#u64

/-- [pingo::field::fold]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.fold_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize)
  (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × Std.U64) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let i1 ← Array.index_usize x i
    let (i2, carry1) ← field.adc i1 carry 0#u64
    let a ← Array.update x i i2
    ok (cont (iter1, a, carry1))

/-- [pingo::field::fold]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.fold_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U64 4#usize)
  (carry : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, x1, carry1) => field.fold_loop.body iter1 x1 carry1)
    (iter, x, carry)

/-- [pingo::field::fold]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.fold
  (x : Array Std.U64 4#usize) (top : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let i ← top <<< 1#i32
  let i1 ← Array.index_usize x 3#usize
  let i2 ← i1 >>> 63#i32
  let i3 ← lift (i ||| i2)
  let i4 ← core.hint.black_box i3
  let carry ← lift (core.num.U64.wrapping_mul i4 19#u64)
  let i5 ← core.num.U64.MAX >>> 1#i32
  let i6 ← Array.index_usize x 3#usize
  let i7 ← lift (i6 &&& i5)
  let a ← Array.update x 3#usize i7
  let x1 ← field.fold_loop { start := 0#usize, «end» := 4#usize } a carry
  field.once x1

/-- [pingo::field::{pingo::field::Fe}::ONE]
    Source: 'glaze/shared/src/field.rs' -/
@[global_simps, irreducible]
def _root_.pingo.field.Fe.ONE : field.Fe :=
  Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ]

/-- [pingo::field::{pingo::field::Fe}::small]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.small (x : Std.U64) : Result field.Fe := do
  ok (Array.make 4#usize [ x, 0#u64, 0#u64, 0#u64 ])

/-- [pingo::field::{impl core::ops::arith::Sub<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::sub]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe) (b : field.Fe)
  (out : Array Std.U64 4#usize) (borrow : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe × field.Fe ×
    (Array Std.U64 4#usize) × Std.U64) ((Array Std.U64 4#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, borrow))
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b i
    let (i3, borrow1) ← field.sbb i1 i2 borrow
    let a ← Array.update out i i3
    ok (cont (iter1, self, b, a, borrow1))

/-- [pingo::field::{impl core::ops::arith::Sub<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::sub]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe) (b : field.Fe)
  (out : Array Std.U64 4#usize) (borrow : Std.U64) :
  Result ((Array Std.U64 4#usize) × Std.U64)
  := do
  loop
    (fun (iter1, self1, b1, out1, borrow1) =>
      field.Fe.Insts.CoreOpsArithSubFeFe.sub_loop.body iter1 self1 b1 out1
      borrow1)
    (iter, self, b, out, borrow)

/-- [pingo::field::{impl core::ops::arith::Sub<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::sub]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreOpsArithSubFeFe.sub
  (self : field.Fe) (b : field.Fe) : Result field.Fe := do
  let out := Array.repeat 4#usize 0#u64
  let (out1, borrow) ←
    field.Fe.Insts.CoreOpsArithSubFeFe.sub_loop
      { start := 0#usize, «end» := 4#usize } self b out 0#u64
  let a ← field.raised out1 borrow
  ok a

/-- [pingo::field::{pingo::field::Fe}::signed]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.signed (x : Std.I128) : Result field.Fe := do
  let i ← x >>> 127#i32
  let i1 ← lift (IScalar.hcast .U64 i)
  let minus ← core.hint.black_box i1
  let i2 ← lift (IScalar.hcast .U64 x)
  let i3 ← x >>> 64#i32
  let i4 ← lift (IScalar.hcast .U64 i3)
  let a ← field.fold (Array.make 4#usize [ i2, i4, minus, minus ]) 0#u64
  let i5 ← lift (38#u64 &&& minus)
  let f ← field.Fe.small i5
  field.Fe.Insts.CoreOpsArithSubFeFe.sub a f

/-- [pingo::field::{pingo::field::Fe}::of_wide]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.Fe.of_wide_loop.body
  (t : Array Std.U64 8#usize) (iter : core.ops.range.Range Std.Usize)
  (low : Array Std.U64 4#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × Std.U64) ((Array Std.U64 4#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, carry))
  | some i =>
    let i1 ← Array.index_usize t i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← i + 4#usize
    let i4 ← Array.index_usize t i3
    let i5 ← lift (UScalar.cast .U128 i4)
    let i6 ← 38#u128 * i5
    let i7 ← i2 + i6
    let i8 ← lift (UScalar.cast .U128 carry)
    let x ← i7 + i8
    let i9 ← lift (UScalar.cast .U64 x)
    let a ← Array.update low i i9
    let i10 ← x >>> 64#i32
    let carry1 ← lift (UScalar.cast .U64 i10)
    ok (cont (iter1, a, carry1))

/-- [pingo::field::{pingo::field::Fe}::of_wide]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.Fe.of_wide_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U64 8#usize)
  (low : Array Std.U64 4#usize) (carry : Std.U64) :
  Result ((Array Std.U64 4#usize) × Std.U64)
  := do
  loop
    (fun (iter1, low1, carry1) => field.Fe.of_wide_loop.body t iter1 low1
      carry1)
    (iter, low, carry)

/-- [pingo::field::{pingo::field::Fe}::of_wide]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.of_wide (t : Array Std.U64 8#usize) : Result field.Fe := do
  let low := Array.repeat 4#usize 0#u64
  let (low1, carry) ←
    field.Fe.of_wide_loop { start := 0#usize, «end» := 4#usize } t low 0#u64
  let a ← field.fold low1 carry
  ok a

/-- [pingo::field::{pingo::field::Fe}::of_stream]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.of_stream (b : Array Std.U8 32#usize) : Result field.Fe := do
  let a ← field.words b
  field.Fe.of_words a

/-- [pingo::field::{pingo::field::Fe}::words]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.words (self : field.Fe) : Result (Array Std.U64 4#usize) := do
  ok self

/-- [pingo::field::{impl core::ops::arith::Mul<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::mul]: loop body 1:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : field.Fe)
  (b : field.Fe) (t : Array Std.U64 8#usize) (carry : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe × field.Fe ×
    (Array Std.U64 8#usize) × Std.U64) (field.Fe × field.Fe × (Array Std.U64
    8#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, b, t, carry))
  | some j =>
    let i1 ← Array.index_usize self i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Array.index_usize b j
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 * i4
    let i6 ← i + j
    let i7 ← Array.index_usize t i6
    let i8 ← lift (UScalar.cast .U128 i7)
    let i9 ← i5 + i8
    let i10 ← lift (UScalar.cast .U128 carry)
    let x ← i9 + i10
    let i11 ← i + j
    let i12 ← lift (UScalar.cast .U64 x)
    let a ← Array.update t i11 i12
    let i13 ← x >>> 64#i32
    let carry1 ← lift (UScalar.cast .U64 i13)
    ok (cont (iter1, self, b, a, carry1))

/-- [pingo::field::{impl core::ops::arith::Mul<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::mul]: loop 1:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe) (b : field.Fe)
  (t : Array Std.U64 8#usize) (i : Std.Usize) (carry : Std.U64) :
  Result (field.Fe × field.Fe × (Array Std.U64 8#usize) × Std.U64)
  := do
  loop
    (fun (iter1, self1, b1, t1, carry1) =>
      field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0.body i iter1 self1 b1
      t1 carry1)
    (iter, self, b, t, carry)

/-- [pingo::field::{impl core::ops::arith::Mul<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::mul]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe) (b : field.Fe)
  (t : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fe × field.Fe ×
    (Array Std.U64 8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let (self1, b1, t1, carry) ←
      field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0_loop0
        { start := 0#usize, «end» := 4#usize } self b t i 0#u64
    let i1 ← i + 4#usize
    let a ← Array.update t1 i1 carry
    ok (cont (iter1, self1, b1, a))

/-- [pingo::field::{impl core::ops::arith::Mul<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::mul]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0
  (iter : core.ops.range.Range Std.Usize) (self : field.Fe) (b : field.Fe)
  (t : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, self1, b1, t1) =>
      field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0.body iter1 self1 b1 t1)
    (iter, self, b, t)

/-- [pingo::field::{impl core::ops::arith::Mul<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}::mul]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreOpsArithMulFeFe.mul
  (self : field.Fe) (b : field.Fe) : Result field.Fe := do
  let t := Array.repeat 8#usize 0#u64
  let t1 ←
    field.Fe.Insts.CoreOpsArithMulFeFe.mul_loop0
      { start := 0#usize, «end» := 4#usize } self b t
  field.Fe.of_wide t1

/-- [pingo::field::{pingo::field::Fe}::inverse]: loop body 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop_body]
def _root_.pingo.field.Fe.inverse_loop.body
  (self : field.Fe)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (out : field.Fe) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.I32)) × field.Fe) field.Fe)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul out out
    if i != 2#i32
    then
      if i != 4#i32
      then
        let out2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul out1 self
        ok (cont (iter1, out2))
      else ok (cont (iter1, out1))
    else ok (cont (iter1, out1))

/-- [pingo::field::{pingo::field::Fe}::inverse]: loop 0:
    Source: 'glaze/shared/src/field.rs' -/
@[rust_loop]
def _root_.pingo.field.Fe.inverse_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (self : field.Fe) (out : field.Fe) :
  Result field.Fe
  := do
  loop
    (fun (iter1, out1) => field.Fe.inverse_loop.body self iter1 out1)
    (iter, out)

/-- [pingo::field::{pingo::field::Fe}::inverse]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.inverse (self : field.Fe) : Result field.Fe := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      { start := 0#i32, «end» := 255#i32 }
  field.Fe.inverse_loop iter self field.Fe.ONE

/-- Trait implementation: [pingo::field::{impl core::ops::arith::Add<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreOpsArithAddFeFe : glaze_proof.core.ops.arith.Add field.Fe field.Fe
  field.Fe := {
  add := field.Fe.Insts.CoreOpsArithAddFeFe.add
}

/-- Trait implementation: [pingo::field::{impl core::ops::arith::Sub<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreOpsArithSubFeFe : glaze_proof.core.ops.arith.Sub field.Fe field.Fe
  field.Fe := {
  sub := field.Fe.Insts.CoreOpsArithSubFeFe.sub
}

/-- [pingo::field::{impl core::ops::arith::Neg<pingo::field::Fe> for pingo::field::Fe}::neg]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.CoreOpsArithNegFe.neg
  (self : field.Fe) : Result field.Fe := do
  field.Fe.Insts.CoreOpsArithSubFeFe.sub field.Fe.ZERO self

/-- Trait implementation: [pingo::field::{impl core::ops::arith::Neg<pingo::field::Fe> for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreOpsArithNegFe : glaze_proof.core.ops.arith.Neg field.Fe field.Fe
  := {
  neg := field.Fe.Insts.CoreOpsArithNegFe.neg
}

/-- Trait implementation: [pingo::field::{impl core::ops::arith::Mul<pingo::field::Fe, pingo::field::Fe> for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.CoreOpsArithMulFeFe : glaze_proof.core.ops.arith.Mul field.Fe field.Fe
  field.Fe := {
  mul := field.Fe.Insts.CoreOpsArithMulFeFe.mul
}

/-- [pingo::field::{impl zeroize::Zeroize for pingo::field::Fe}::zeroize]:
    Source: 'glaze/shared/src/field.rs' -/
def _root_.pingo.field.Fe.Insts.ZeroizeZeroize.zeroize
  (self : field.Fe) : Result field.Fe := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- Trait implementation: [pingo::field::{impl zeroize::Zeroize for pingo::field::Fe}]
    Source: 'glaze/shared/src/field.rs' -/
@[reducible]
def _root_.pingo.field.Fe.Insts.ZeroizeZeroize : zeroize.Zeroize field.Fe := {
  zeroize := field.Fe.Insts.ZeroizeZeroize.zeroize
}

end pingo
