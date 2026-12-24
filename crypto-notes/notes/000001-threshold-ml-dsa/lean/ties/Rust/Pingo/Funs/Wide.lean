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

/-- [pingo::wide::{pingo::wide::Wide}::halves]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.halves (self : wide.Wide) : Result (Std.U128 × Std.U128) := do
  let i ← Array.index_usize self 3#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← i1 <<< 64#i32
  let i3 ← Array.index_usize self 2#usize
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← lift (i2 ||| i4)
  let i6 ← Array.index_usize self 1#usize
  let i7 ← lift (UScalar.cast .U128 i6)
  let i8 ← i7 <<< 64#i32
  let i9 ← Array.index_usize self 0#usize
  let i10 ← lift (UScalar.cast .U128 i9)
  let i11 ← lift (i8 ||| i10)
  ok (i5, i11)

/-- [pingo::wide::{pingo::wide::Wide}::up]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.Wide.up_loop.body
  (words : Std.Usize) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (self : wide.Wide) (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide × (Array
    Std.U64 4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i - words
    let i2 ← Array.index_usize self i1
    let (_, index_mut_back) ← Array.index_mut_usize out i
    let i3 ← i2 <<< bits
    if i > words
    then
      if bits > 0#u32
      then
        let i4 ← i - words
        let i5 ← i4 - 1#usize
        let i6 ← Array.index_usize self i5
        let i7 ← 64#u32 - bits
        let i8 ← i6 >>> i7
        let out1 := index_mut_back i3
        let i9 ← Array.index_usize out1 i
        let i10 ← lift (i9 ||| i8)
        let a ← Array.update out1 i i10
        ok (cont (iter1, self, a))
      else let a := index_mut_back i3
           ok (cont (iter1, self, a))
    else let a := index_mut_back i3
         ok (cont (iter1, self, a))

/-- [pingo::wide::{pingo::wide::Wide}::up]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.Wide.up_loop
  (iter : core.ops.range.Range Std.Usize) (self : wide.Wide)
  (words : Std.Usize) (bits : Std.U32) (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, self1, out1) => wide.Wide.up_loop.body words bits iter1 self1
      out1)
    (iter, self, out)

/-- [pingo::wide::{pingo::wide::Wide}::up]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.up (self : wide.Wide) (n : Std.U32) : Result wide.Wide := do
  let i ← n / 64#u32
  let words ← lift (UScalar.cast .Usize i)
  let bits ← n % 64#u32
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    wide.Wide.up_loop { start := words, «end» := 4#usize } self words bits out
  ok out1

/-- [pingo::wide::{pingo::wide::Wide}::down]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.Wide.down_loop.body
  (words : Std.Usize) (bits : Std.U32) (long : Array Std.U64 5#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    2#usize)) (Array Std.U64 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← words + i
    let i2 ← Array.index_usize long i1
    let (_, index_mut_back) ← Array.index_mut_usize out i
    let i3 ← i2 >>> bits
    if bits > 0#u32
    then
      let i4 ← words + i
      let i5 ← i4 + 1#usize
      let i6 ← Array.index_usize long i5
      let i7 ← 64#u32 - bits
      let i8 ← i6 <<< i7
      let out1 := index_mut_back i3
      let i9 ← Array.index_usize out1 i
      let i10 ← lift (i9 ||| i8)
      let a ← Array.update out1 i i10
      ok (cont (iter1, a))
    else let a := index_mut_back i3
         ok (cont (iter1, a))

/-- [pingo::wide::{pingo::wide::Wide}::down]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.Wide.down_loop
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize) (bits : Std.U32)
  (long : Array Std.U64 5#usize) (out : Array Std.U64 2#usize) :
  Result (Array Std.U64 2#usize)
  := do
  loop
    (fun (iter1, out1) => wide.Wide.down_loop.body words bits long iter1 out1)
    (iter, out)

/-- [pingo::wide::{pingo::wide::Wide}::down]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.down (self : wide.Wide) (n : Std.U32) : Result Std.I128 := do
  let i ← n / 64#u32
  let words ← lift (UScalar.cast .Usize i)
  let bits ← n % 64#u32
  let i1 ← Array.index_usize self 3#usize
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← i2 >>> 63#i32
  let sign ← lift (IScalar.hcast .U64 i3)
  let i4 ← Array.index_usize self 0#usize
  let i5 ← Array.index_usize self 1#usize
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize self 3#usize
  let out := Array.repeat 2#usize 0#u64
  let out1 ←
    wide.Wide.down_loop { start := 0#usize, «end» := 2#usize } words bits
      (Array.make 5#usize [ i4, i5, i6, i7, sign ]) out
  let i8 ← Array.index_usize out1 1#usize
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← i9 <<< 64#i32
  let i11 ← Array.index_usize out1 0#usize
  let i12 ← lift (UScalar.cast .U128 i11)
  let i13 ← lift (i10 ||| i12)
  ok (UScalar.hcast .I128 i13)

/-- [pingo::wide::{pingo::wide::Wide}::plus]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.Wide.plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : wide.Wide) (b : wide.Wide)
  (out : Array Std.U64 4#usize) (carry : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × wide.Wide × wide.Wide
    × (Array Std.U64 4#usize) × Std.U128) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← Array.index_usize b i
    let i4 ← lift (UScalar.cast .U128 i3)
    let i5 ← i2 + i4
    let t ← i5 + carry
    let i6 ← lift (UScalar.cast .U64 t)
    let a ← Array.update out i i6
    let carry1 ← t >>> 64#i32
    ok (cont (iter1, self, b, a, carry1))

/-- [pingo::wide::{pingo::wide::Wide}::plus]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.Wide.plus_loop
  (iter : core.ops.range.Range Std.Usize) (self : wide.Wide) (b : wide.Wide)
  (out : Array Std.U64 4#usize) (carry : Std.U128) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, self1, b1, out1, carry1) => wide.Wide.plus_loop.body iter1
      self1 b1 out1 carry1)
    (iter, self, b, out, carry)

/-- [pingo::wide::{pingo::wide::Wide}::plus]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.plus (self : wide.Wide) (b : wide.Wide) : Result wide.Wide := do
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    wide.Wide.plus_loop { start := 0#usize, «end» := 4#usize } self b out
      0#u128
  ok out1

/-- [pingo::wide::{pingo::wide::Wide}::minus]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.minus (self : wide.Wide) (b : wide.Wide) : Result wide.Wide := do
  let i ← Array.index_usize b 0#usize
  let i1 ← lift (~~~ i)
  let i2 ← Array.index_usize b 1#usize
  let i3 ← lift (~~~ i2)
  let i4 ← Array.index_usize b 2#usize
  let i5 ← lift (~~~ i4)
  let i6 ← Array.index_usize b 3#usize
  let i7 ← lift (~~~ i6)
  let w ← wide.Wide.plus self (Array.make 4#usize [ i1, i3, i5, i7 ])
  wide.Wide.plus w (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])

/-- [pingo::wide::pick]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.pick
  (mask : Std.U64) (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let i ← lift (IScalar.hcast .U64 b)
  let i1 ← lift (IScalar.hcast .U64 a)
  let i2 ← lift (IScalar.hcast .U64 b)
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← lift (mask &&& i3)
  let low ← lift (i ^^^ i4)
  let i5 ← b >>> 64#i32
  let i6 ← lift (IScalar.hcast .U64 i5)
  let i7 ← a >>> 64#i32
  let i8 ← lift (IScalar.hcast .U64 i7)
  let i9 ← b >>> 64#i32
  let i10 ← lift (IScalar.hcast .U64 i9)
  let i11 ← lift (i8 ^^^ i10)
  let i12 ← lift (mask &&& i11)
  let high ← lift (i6 ^^^ i12)
  let i13 ← lift (UScalar.cast .U128 high)
  let i14 ← i13 <<< 64#i32
  let i15 ← lift (UScalar.cast .U128 low)
  let i16 ← lift (i14 ||| i15)
  ok (UScalar.hcast .I128 i16)

/-- [pingo::wide::negative]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.negative (x : Std.I128) : Result Std.U64 := do
  let i ← x >>> 127#i32
  let i1 ← lift (IScalar.hcast .U64 i)
  core.hint.black_box i1

/-- [pingo::wide::{pingo::wide::Wide}::product]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.product (a : Std.I128) (b : Std.I128) : Result wide.Wide := do
  let i ← lift (IScalar.hcast .U128 a)
  let i1 ← lift (IScalar.hcast .U128 b)
  let (hi, lo) ← glaze.fixed.wide_mul i i1
  let i2 ← wide.negative a
  let i3 ← wide.pick i2 b 0#i128
  let i4 ← lift (IScalar.hcast .U128 i3)
  let i5 ← lift (core.num.U128.wrapping_sub hi i4)
  let i6 ← wide.negative b
  let i7 ← wide.pick i6 a 0#i128
  let i8 ← lift (IScalar.hcast .U128 i7)
  let hi1 ← lift (core.num.U128.wrapping_sub i5 i8)
  let i9 ← lift (UScalar.cast .U64 lo)
  let i10 ← lo >>> 64#i32
  let i11 ← lift (UScalar.cast .U64 i10)
  let i12 ← lift (UScalar.cast .U64 hi1)
  let i13 ← hi1 >>> 64#i32
  let i14 ← lift (UScalar.cast .U64 i13)
  ok (Array.make 4#usize [ i9, i11, i12, i14 ])

/-- [pingo::wide::{pingo::wide::Wide}::of]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.of (x : Std.I128) : Result wide.Wide := do
  let i ← x >>> 127#i32
  let sign ← lift (IScalar.hcast .U64 i)
  let i1 ← lift (IScalar.hcast .U64 x)
  let i2 ← x >>> 64#i32
  let i3 ← lift (IScalar.hcast .U64 i2)
  ok (Array.make 4#usize [ i1, i3, sign, sign ])

/-- [pingo::wide::{pingo::wide::Wide}::root]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.root (self : wide.Wide) : Result Std.I128 := do
  let (hi, lo) ← wide.Wide.halves self
  let i ← glaze.fixed.isqrt_wide hi lo
  ok (UScalar.hcast .I128 i)

/-- [pingo::wide::{pingo::wide::Wide}::ZERO]
    Source: 'glaze/shared/src/wide.rs' -/
@[global_simps, irreducible]
def _root_.pingo.wide.Wide.ZERO : wide.Wide := let a := Array.repeat 4#usize 0#u64
                                               a

/-- [pingo::wide::{impl core::clone::Clone for pingo::wide::Wide}::clone]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.Insts.CoreCloneClone.clone
  (self : wide.Wide) : Result wide.Wide := do
  ok self

/-- Trait implementation: [pingo::wide::{impl core::clone::Clone for pingo::wide::Wide}]
    Source: 'glaze/shared/src/wide.rs' -/
@[reducible]
def _root_.pingo.wide.Wide.Insts.CoreCloneClone : core.clone.Clone wide.Wide := {
  clone := wide.Wide.Insts.CoreCloneClone.clone
}

/-- [pingo::wide::{impl zeroize::Zeroize for pingo::wide::Wide}::zeroize]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.Insts.ZeroizeZeroize.zeroize
  (self : wide.Wide) : Result wide.Wide := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- Trait implementation: [pingo::wide::{impl zeroize::Zeroize for pingo::wide::Wide}]
    Source: 'glaze/shared/src/wide.rs' -/
@[reducible]
def _root_.pingo.wide.Wide.Insts.ZeroizeZeroize : zeroize.Zeroize wide.Wide := {
  zeroize := wide.Wide.Insts.ZeroizeZeroize.zeroize
}

/-- [pingo::wide::four_small::SIDE]
    Source: 'glaze/shared/src/wide.rs' -/
@[global_simps, irreducible] def _root_.pingo.wide.four_small.SIDE : Std.Usize := 8#usize

/-- [pingo::wide::N]
    Source: 'glaze/shared/src/wide.rs' -/
@[global_simps, irreducible] def _root_.pingo.wide.N : Std.Usize := 256#usize

/-- [pingo::wide::four_small]: loop body 3:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.four_small_loop0_loop0_loop0_loop0.body
  (x : Array Std.I64 4#usize) (near : Slice (Array Std.I64 4#usize))
  (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 4#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    4#usize) 8#usize)) (Array (Array Std.I64 4#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some p =>
    let i ← Array.index_usize x p
    let i1 ← lift (IScalar.cast .I32 i)
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← wide.four_small.SIDE - 1#usize
    let i4 ← i3 - s
    let a ← Slice.index_usize near i4
    let i5 ← Array.index_usize a p
    let i6 ← lift (IScalar.cast .I32 i5)
    let i7 ← lift (IScalar.cast .I64 i6)
    let product ← lift (core.num.I64.wrapping_mul i2 i7)
    let a1 ← Array.index_usize sums s
    let i8 ← Array.index_usize a1 p
    let i9 ← lift (core.num.I64.wrapping_add i8 product)
    let (a2, index_mut_back) ← Array.index_mut_usize sums s
    let a3 ← Array.update a2 p i9
    let a4 := index_mut_back a3
    ok (cont (iter1, a4))

/-- [pingo::wide::four_small]: loop 3:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.four_small_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 4#usize) 8#usize) (x : Array Std.I64 4#usize)
  (near : Slice (Array Std.I64 4#usize)) (s : Std.Usize) :
  Result (Array (Array Std.I64 4#usize) 8#usize)
  := do
  loop
    (fun (iter1, sums1) => wide.four_small_loop0_loop0_loop0_loop0.body x near
      s iter1 sums1)
    (iter, sums)

/-- [pingo::wide::four_small]: loop body 2:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.four_small_loop0_loop0_loop0.body
  (x : Array Std.I64 4#usize) (near : Slice (Array Std.I64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 4#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    4#usize) 8#usize)) (Array (Array Std.I64 4#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some s =>
    let sums1 ←
      wide.four_small_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 4#usize } sums x near s
    ok (cont (iter1, sums1))

/-- [pingo::wide::four_small]: loop 2:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.four_small_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 4#usize) 8#usize) (x : Array Std.I64 4#usize)
  (near : Slice (Array Std.I64 4#usize)) :
  Result (Array (Array Std.I64 4#usize) 8#usize)
  := do
  loop
    (fun (iter1, sums1) => wide.four_small_loop0_loop0_loop0.body x near iter1
      sums1)
    (iter, sums)

/-- [pingo::wide::four_small]: loop body 1:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.four_small_loop0_loop0.body
  (a : Array Std.I64 256#usize) (rows : Slice (Array Std.I64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 4#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    4#usize) 8#usize)) (Array (Array Std.I64 4#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let i1 ← Array.index_usize a i
    let a1 := Array.repeat 4#usize i1
    let x ← core.hint.black_box a1
    let i2 ← i + wide.four_small.SIDE
    let near ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I64 4#usize)) rows { start := i, «end» := i2 }
    let sums1 ←
      wide.four_small_loop0_loop0_loop0
        { start := 0#usize, «end» := wide.four_small.SIDE } sums x near
    ok (cont (iter1, sums1))

/-- [pingo::wide::four_small]: loop 1:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.four_small_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (rows : Slice (Array Std.I64 4#usize))
  (sums : Array (Array Std.I64 4#usize) 8#usize) :
  Result (Array (Array Std.I64 4#usize) 8#usize)
  := do
  loop
    (fun (iter1, sums1) => wide.four_small_loop0_loop0.body a rows iter1 sums1)
    (iter, sums)

/-- [pingo::wide::four_small]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.four_small_loop0.body
  (a : Array Std.I64 256#usize) (b : Array (Array Std.I64 4#usize) 512#usize)
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (out : Array (Array Std.I64 4#usize) 256#usize) :
  Result (ControlFlow ((core.iter.adapters.step_by.StepBy (core.ops.range.Range
    Std.Usize)) × (Array (Array Std.I64 4#usize) 256#usize)) (Array (Array
    Std.I64 4#usize) 256#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.step_by.IteratorStepBy.next
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← wide.N - wide.four_small.SIDE
    let i1 ← i - k
    let i2 ← 2#usize * wide.N
    let i3 ← i2 - 1#usize
    let i4 ← i3 - k
    let rows ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I64 4#usize))) b
        { start := i1, «end» := i4 }
    let a1 := Array.repeat 4#usize 0#i64
    let sums := Array.repeat 8#usize a1
    let sums1 ←
      wide.four_small_loop0_loop0 { start := 0#usize, «end» := wide.N } a rows
        sums
    let i5 ← k + wide.four_small.SIDE
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.I64 4#usize)))
        out { start := k, «end» := i5 }
    let s1 ← lift (Array.to_slice sums1)
    let s2 ←
      core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 4#usize
        core.marker.CopyI64) s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, out1))

/-- [pingo::wide::four_small]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.four_small_loop0
  (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
  (a : Array Std.I64 256#usize) (b : Array (Array Std.I64 4#usize) 512#usize)
  (out : Array (Array Std.I64 4#usize) 256#usize) :
  Result (Array (Array Std.I64 4#usize) 256#usize)
  := do
  loop
    (fun (iter1, out1) => wide.four_small_loop0.body a b iter1 out1)
    (iter, out)

/-- [pingo::wide::four_small]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.four_small
  (a : Array Std.I64 256#usize) (b : Array (Array Std.I64 4#usize) 512#usize)
  (out : Array (Array Std.I64 4#usize) 256#usize) :
  Result (Array (Array Std.I64 4#usize) 256#usize)
  := do
  let iter ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      { start := 0#usize, «end» := wide.N } wide.four_small.SIDE
  wide.four_small_loop0 iter a b out

/-- [pingo::wide::HALF]
    Source: 'glaze/shared/src/wide.rs' -/
@[global_simps, irreducible] def _root_.pingo.wide.HALF : Std.U32 := 58#u32

/-- [pingo::wide::parts]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.parts_loop.body
  (a : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.I64 256#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    256#usize) 2#usize)) (Array (Array Std.I64 256#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize a i
    let i2 ← 1#i128 <<< wide.HALF
    let i3 ← i2 - 1#i128
    let i4 ← lift (i1 &&& i3)
    let (a1, index_mut_back) ← Array.index_mut_usize out 0#usize
    let i5 ← lift (IScalar.cast .I64 i4)
    let a2 ← Array.update a1 i i5
    let i6 ← Slice.index_usize a i
    let i7 ← i6 >>> wide.HALF
    let out1 := index_mut_back a2
    let (a3, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let i8 ← lift (IScalar.cast .I64 i7)
    let a4 ← Array.update a3 i i8
    let a5 := index_mut_back1 a4
    ok (cont (iter1, a5))

/-- [pingo::wide::parts]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.parts_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.I128)
  (out : Array (Array Std.I64 256#usize) 2#usize) :
  Result (Array (Array Std.I64 256#usize) 2#usize)
  := do
  loop
    (fun (iter1, out1) => wide.parts_loop.body a iter1 out1)
    (iter, out)

/-- [pingo::wide::parts]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.parts
  (a : Slice Std.I128) : Result (Array (Array Std.I64 256#usize) 2#usize) := do
  let a1 := Array.repeat 256#usize 0#i64
  let out := Array.repeat 2#usize a1
  wide.parts_loop { start := 0#usize, «end» := wide.N } a out

/-- [pingo::wide::long]: loop body 1:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.long_loop0_loop0.body
  (b : Array (Array Std.I64 256#usize) 2#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.I64 512#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    512#usize) 2#usize)) (Array (Array Std.I64 512#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some j =>
    let a ← Array.index_usize b p
    let i ← Array.index_usize a j
    let i1 ← wide.N / 2#usize
    let i2 ← i1 + j
    let (a1, index_mut_back) ← Array.index_mut_usize t p
    let a2 ← Array.update a1 i2 i
    let a3 ← Array.index_usize b p
    let i3 ← Array.index_usize a3 j
    let i4 ← 3#usize * wide.N
    let i5 ← i4 / 2#usize
    let i6 ← i5 + j
    let i7 ← 2#usize * wide.N
    let i8 ← i6 % i7
    let t1 := index_mut_back a2
    let (a4, index_mut_back1) ← Array.index_mut_usize t1 p
    let i9 ← -. i3
    let a5 ← Array.update a4 i8 i9
    let a6 := index_mut_back1 a5
    ok (cont (iter1, a6))

/-- [pingo::wide::long]: loop 1:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.long_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (b : Array (Array Std.I64 256#usize) 2#usize)
  (t : Array (Array Std.I64 512#usize) 2#usize) (p : Std.Usize) :
  Result (Array (Array Std.I64 512#usize) 2#usize)
  := do
  loop
    (fun (iter1, t1) => wide.long_loop0_loop0.body b p iter1 t1)
    (iter, t)

/-- [pingo::wide::long]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.long_loop0.body
  (b : Array (Array Std.I64 256#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.I64 512#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    512#usize) 2#usize)) (Array (Array Std.I64 512#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some p =>
    let t1 ← wide.long_loop0_loop0 { start := 0#usize, «end» := wide.N } b t p
    ok (cont (iter1, t1))

/-- [pingo::wide::long]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.long_loop0
  (iter : core.ops.range.Range Std.Usize)
  (b : Array (Array Std.I64 256#usize) 2#usize)
  (t : Array (Array Std.I64 512#usize) 2#usize) :
  Result (Array (Array Std.I64 512#usize) 2#usize)
  := do
  loop
    (fun (iter1, t1) => wide.long_loop0.body b iter1 t1)
    (iter, t)

/-- [pingo::wide::long]: loop body 3:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.long_loop1_loop0.body
  (a : Array (Array Std.I64 256#usize) 2#usize) (low : Slice Std.I64)
  (high : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (s0 : Std.I128) (s2 : Std.I128) (s1 : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128 × Std.I128 ×
    Std.I128) (Std.I128 × Std.I128 × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s0, s2, s1))
  | some i =>
    let a1 ← Array.index_usize a 0#usize
    let i1 ← Array.index_usize a1 i
    let a0 ← lift (IScalar.cast .I128 i1)
    let a2 ← Array.index_usize a 1#usize
    let i2 ← Array.index_usize a2 i
    let a11 ← lift (IScalar.cast .I128 i2)
    let i3 ← wide.N / 2#usize
    let i4 ← i3 - i
    let i5 ← Slice.index_usize low i4
    let i6 ← wide.N / 2#usize
    let i7 ← i6 + i
    let i8 ← Slice.index_usize low i7
    let i9 ← lift (core.num.I64.wrapping_add i5 i8)
    let b0 ← lift (IScalar.cast .I128 i9)
    let i10 ← wide.N / 2#usize
    let i11 ← i10 - i
    let i12 ← Slice.index_usize high i11
    let i13 ← wide.N / 2#usize
    let i14 ← i13 + i
    let i15 ← Slice.index_usize high i14
    let i16 ← lift (core.num.I64.wrapping_add i12 i15)
    let b1 ← lift (IScalar.cast .I128 i16)
    let i17 ← lift (core.num.I128.wrapping_mul a0 b0)
    let s01 ← lift (core.num.I128.wrapping_add s0 i17)
    let i18 ← lift (core.num.I128.wrapping_mul a0 b1)
    let i19 ← lift (core.num.I128.wrapping_add s1 i18)
    let i20 ← lift (core.num.I128.wrapping_mul a11 b0)
    let s11 ← lift (core.num.I128.wrapping_add i19 i20)
    let i21 ← lift (core.num.I128.wrapping_mul a11 b1)
    let s21 ← lift (core.num.I128.wrapping_add s2 i21)
    ok (cont (iter1, s01, s21, s11))

/-- [pingo::wide::long]: loop 3:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.long_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.I64 256#usize) 2#usize) (low : Slice Std.I64)
  (high : Slice Std.I64) (s0 : Std.I128) (s2 : Std.I128) (s1 : Std.I128) :
  Result (Std.I128 × Std.I128 × Std.I128)
  := do
  loop
    (fun (iter1, s01, s21, s11) => wide.long_loop1_loop0.body a low high iter1
      s01 s21 s11)
    (iter, s0, s2, s1)

/-- [pingo::wide::long]: loop body 2:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.long_loop1.body
  (a : Array (Array Std.I64 256#usize) 2#usize)
  (t : Array (Array Std.I64 512#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec wide.Wide) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wide.Wide)) (alloc.vec.Vec wide.Wide))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a1 ← Array.index_usize t 0#usize
    let i ← k + wide.N
    let low ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) a1
        { start := k, «end» := i }
    let a2 ← Array.index_usize t 1#usize
    let i1 ← k + wide.N
    let high ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) a2
        { start := k, «end» := i1 }
    let a3 ← Array.index_usize a 0#usize
    let i2 ← Array.index_usize a3 0#usize
    let a0 ← lift (IScalar.cast .I128 i2)
    let a4 ← Array.index_usize a 1#usize
    let i3 ← Array.index_usize a4 0#usize
    let a11 ← lift (IScalar.cast .I128 i3)
    let i4 ← wide.N / 2#usize
    let i5 ← Slice.index_usize low i4
    let b0 ← lift (IScalar.cast .I128 i5)
    let i6 ← wide.N / 2#usize
    let i7 ← Slice.index_usize high i6
    let b1 ← lift (IScalar.cast .I128 i7)
    let s0 ← lift (core.num.I128.wrapping_mul a0 b0)
    let s2 ← lift (core.num.I128.wrapping_mul a11 b1)
    let i8 ← lift (core.num.I128.wrapping_mul a0 b1)
    let i9 ← lift (core.num.I128.wrapping_mul a11 b0)
    let s1 ← lift (core.num.I128.wrapping_add i8 i9)
    let i10 ← wide.N / 2#usize
    let (s01, s21, s11) ←
      wide.long_loop1_loop0 { start := 1#usize, «end» := i10 } a low high s0 s2
        s1
    let w ← wide.Wide.of s01
    let w1 ← wide.Wide.of s11
    let w2 ← wide.Wide.up w1 wide.HALF
    let w3 ← wide.Wide.plus w w2
    let w4 ← wide.Wide.of s21
    let i11 ← 2#u32 * wide.HALF
    let w5 ← wide.Wide.up w4 i11
    let w6 ← wide.Wide.plus w3 w5
    let out1 ← alloc.vec.Vec.push out w6
    ok (cont (iter1, out1))

/-- [pingo::wide::long]: loop 2:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.long_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.I64 256#usize) 2#usize)
  (t : Array (Array Std.I64 512#usize) 2#usize) (out : alloc.vec.Vec wide.Wide)
  :
  Result (alloc.vec.Vec wide.Wide)
  := do
  loop
    (fun (iter1, out1) => wide.long_loop1.body a t iter1 out1)
    (iter, out)

/-- [pingo::wide::long]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.long
  (a : Slice Std.I128) (b : Slice Std.I128) :
  Result (alloc.vec.Vec wide.Wide)
  := do
  let a1 ← wide.parts a
  let b1 ← wide.parts b
  let a2 := Array.repeat 512#usize 0#i64
  let t := Array.repeat 2#usize a2
  let t1 ← wide.long_loop0 { start := 0#usize, «end» := 2#usize } b1 t
  let out := alloc.vec.Vec.with_capacity wide.Wide wide.N
  let out1 ← wide.long_loop1 { start := 0#usize, «end» := wide.N } a1 t1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) b1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 512#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) t1
  ok out1

/-- [pingo::wide::turned]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.turned_loop.body
  (b : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    512#usize)) (Array Std.I64 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize b j
    let i1 ← wide.N - 1#usize
    let i2 ← i1 - j
    let out1 ← Array.update out i2 i
    let i3 ← Array.index_usize b j
    let i4 ← 2#usize * wide.N
    let i5 ← i4 - 1#usize
    let i6 ← i5 - j
    let i7 ← -. i3
    let a ← Array.update out1 i6 i7
    ok (cont (iter1, a))

/-- [pingo::wide::turned]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.turned_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.I64 256#usize)
  (out : Array Std.I64 512#usize) :
  Result (Array Std.I64 512#usize)
  := do
  loop
    (fun (iter1, out1) => wide.turned_loop.body b iter1 out1)
    (iter, out)

/-- [pingo::wide::turned]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.turned
  (b : Array Std.I64 256#usize) : Result (Array Std.I64 512#usize) := do
  let out := Array.repeat 512#usize 0#i64
  wide.turned_loop { start := 0#usize, «end» := wide.N } b out

/-- [pingo::wide::add_small]: loop body 1:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.add_small_loop0_loop0.body
  (a : Array Std.I64 256#usize) (row : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← lift (IScalar.cast .I64 i2)
    let i4 ← Slice.index_usize row i
    let i5 ← lift (IScalar.cast .I32 i4)
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← lift (core.num.I64.wrapping_mul i3 i6)
    let sum1 ← lift (core.num.I64.wrapping_add sum i7)
    ok (cont (iter1, sum1))

/-- [pingo::wide::add_small]: loop 1:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.add_small_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (row : Slice Std.I64) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => wide.add_small_loop0_loop0.body a row iter1 sum1)
    (iter, sum)

/-- [pingo::wide::add_small]: loop body 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop_body]
def _root_.pingo.wide.add_small_loop0.body
  (a : Array Std.I64 256#usize) (t : Array Std.I64 512#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← wide.N - 1#usize
    let i1 ← i - k
    let i2 ← 2#usize * wide.N
    let i3 ← i2 - 1#usize
    let i4 ← i3 - k
    let row ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)) t
        { start := i1, «end» := i4 }
    let sum ←
      wide.add_small_loop0_loop0 { start := 0#usize, «end» := wide.N } a row
        0#i64
    let i5 ← Array.index_usize out k
    let i6 ← lift (core.num.I64.wrapping_add i5 sum)
    let a1 ← Array.update out k i6
    ok (cont (iter1, a1))

/-- [pingo::wide::add_small]: loop 0:
    Source: 'glaze/shared/src/wide.rs' -/
@[rust_loop]
def _root_.pingo.wide.add_small_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (out : Array Std.I64 256#usize) (t : Array Std.I64 512#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => wide.add_small_loop0.body a t iter1 out1)
    (iter, out)

/-- [pingo::wide::add_small]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.add_small
  (a : Array Std.I64 256#usize) (b : Array Std.I64 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  let t ← wide.turned b
  let out1 ← wide.add_small_loop0 { start := 0#usize, «end» := wide.N } a out t
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) t
  ok out1

/-- [pingo::wide::{pingo::wide::Divisor}::divide]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Divisor.divide
  (self : wide.Divisor) (x : Std.I128) : Result (Std.I128 × Std.I128) := do
  let i ← lift (IScalar.hcast .U128 x)
  let i1 ← lift (core.num.U128.wrapping_mul self.lift self.d)
  let u ← lift (core.num.U128.wrapping_add i i1)
  let (q, _) ← glaze.fixed.wide_mul u self.inverse
  let i2 ← lift (core.num.U128.wrapping_mul q self.d)
  let i3 ← lift (core.num.U128.wrapping_sub u i2)
  let r ← lift (UScalar.cast .U64 i3)
  let i4 ← lift (UScalar.cast .U64 self.d)
  let i5 ← lift (core.num.U64.wrapping_sub r i4)
  let i6 ← lift (UScalar.hcast .I64 i5)
  let i7 ← i6 >>> 63#i32
  let i8 ← lift (IScalar.hcast .U64 i7)
  let i9 ← core.hint.black_box i8
  let more ← lift (~~~ i9)
  let i10 ← lift (more &&& 1#u64)
  let i11 ← lift (UScalar.cast .U128 i10)
  let i12 ← lift (core.num.U128.wrapping_add q i11)
  let q1 ← lift (core.num.U128.wrapping_sub i12 self.lift)
  let i13 ← lift (UScalar.hcast .I128 q1)
  let i14 ← lift (UScalar.cast .U64 self.d)
  let i15 ← lift (more &&& i14)
  let i16 ← lift (core.num.U64.wrapping_sub r i15)
  let i17 ← lift (UScalar.hcast .I128 i16)
  ok (i13, i17)

/-- [pingo::wide::{pingo::wide::Divisor}::new]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Divisor.new (d : Std.U64) : Result wide.Divisor := do
  massert (2#u64 <= d)
  let i ← 1#u64 <<< 62#i32
  massert (d <= i)
  let d1 ← lift (UScalar.cast .U128 d)
  let i1 ← core.num.U128.MAX / d1
  let i2 ← 1#u128 <<< 124#i32
  let i3 ← i2 / d1
  let i4 ← i3 + 1#u128
  ok { d := d1, inverse := i1, lift := i4 }

/-- Trait implementation: [pingo::wide::{impl core::marker::Copy for pingo::wide::Wide}]
    Source: 'glaze/shared/src/wide.rs' -/
@[reducible]
def _root_.pingo.wide.Wide.Insts.CoreMarkerCopy : core.marker.Copy wide.Wide := {
  cloneInst := wide.Wide.Insts.CoreCloneClone
}

/-- [pingo::wide::larger]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.larger (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let i ← a - b
  let i1 ← wide.negative i
  wide.pick i1 b a

/-- [pingo::wide::{pingo::wide::Wide}::over]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Wide.over (self : wide.Wide) (d : Std.U128) : Result Std.I128 := do
  let (hi, lo) ← wide.Wide.halves self
  let i ← glaze.fixed.wide_div hi lo d
  ok (UScalar.hcast .I128 i)

/-- [pingo::wide::{impl core::clone::Clone for pingo::wide::Divisor}::clone]:
    Source: 'glaze/shared/src/wide.rs' -/
def _root_.pingo.wide.Divisor.Insts.CoreCloneClone.clone
  (self : wide.Divisor) : Result wide.Divisor := do
  ok self

/-- Trait implementation: [pingo::wide::{impl core::clone::Clone for pingo::wide::Divisor}]
    Source: 'glaze/shared/src/wide.rs' -/
@[reducible]
def _root_.pingo.wide.Divisor.Insts.CoreCloneClone : core.clone.Clone wide.Divisor := {
  clone := wide.Divisor.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [pingo::wide::{impl core::marker::Copy for pingo::wide::Divisor}]
    Source: 'glaze/shared/src/wide.rs' -/
@[reducible]
def _root_.pingo.wide.Divisor.Insts.CoreMarkerCopy : core.marker.Copy wide.Divisor := {
  cloneInst := wide.Divisor.Insts.CoreCloneClone
}

end pingo
