-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Stream
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::round::TOP]
    Source: 'glaze/shared/src/round.rs' -/
@[global_simps, irreducible] def _root_.pingo.round.TOP : Result Std.U64 := 1#u64 <<< 63#i32

/-- [pingo::round::PLACES]
    Source: 'glaze/shared/src/round.rs' -/
@[global_simps, irreducible] def _root_.pingo.round.PLACES : Std.Usize := 212#usize

/-- [pingo::round::{pingo::round::Rounder}::new]: loop body 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.new_loop0.body
  (iter : core.ops.range.Range Std.Usize) (below : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done below)
  | some y =>
    let i ← Array.index_usize glaze.tables.ROUND y
    let below1 ← below + i
    ok (cont (iter1, below1))

/-- [pingo::round::{pingo::round::Rounder}::new]: loop 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.new_loop0
  (iter : core.ops.range.Range Std.Usize) (below : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, below1) => round.Rounder.new_loop0.body iter1 below1)
    (iter, below)

/-- [pingo::round::{pingo::round::Rounder}::new]: loop body 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.new_loop1.body
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.I64 212#usize)
  (low : Array Std.I64 212#usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    212#usize) × (Array Std.I64 212#usize) × Std.U128) ((Array Std.I64
    212#usize) × (Array Std.I64 212#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low, sum))
  | some y =>
    let i ← Array.index_usize glaze.tables.ROUND y
    let sum1 ← sum + i
    let i1 ← sum1 >>> 64#i32
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← round.TOP
    let i4 ← lift (i2 ^^^ i3)
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← lift (UScalar.cast .U64 sum1)
    let i7 ← round.TOP
    let i8 ← lift (i6 ^^^ i7)
    let i9 ← lift (UScalar.hcast .I64 i8)
    let a ← Array.update high y i5
    let a1 ← Array.update low y i9
    ok (cont (iter1, a, a1, sum1))

/-- [pingo::round::{pingo::round::Rounder}::new]: loop 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.new_loop1
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.I64 212#usize)
  (low : Array Std.I64 212#usize) (sum : Std.U128) :
  Result ((Array Std.I64 212#usize) × (Array Std.I64 212#usize) × Std.U128)
  := do
  loop
    (fun (iter1, high1, low1, sum1) => round.Rounder.new_loop1.body iter1 high1
      low1 sum1)
    (iter, high, low, sum)

/-- [pingo::round::{pingo::round::Rounder}::new]:
    Source: 'glaze/shared/src/round.rs' -/
def _root_.pingo.round.Rounder.new : Result round.Rounder := do
  let s ← lift (Array.to_slice glaze.tables.ROUND)
  let i := Slice.len s
  let below ← round.Rounder.new_loop0 { start := 1#usize, «end» := i } 0#u128
  let high := Array.repeat 212#usize 0#i64
  let low := Array.repeat 212#usize 0#i64
  let (high1, low1, sum) ←
    round.Rounder.new_loop1 { start := 0#usize, «end» := round.PLACES } high
      low below
  ok { high := high1, low := low1, below, all := sum }

/-- [pingo::round::{pingo::round::Rounder}::value]: loop body 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.value_loop.body
  (a : Array Std.I64 212#usize) (a1 : Array Std.I64 212#usize) (high : Std.I64)
  (low : Std.I64) (iter : core.ops.range.Range Std.Usize) (above : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done above)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize a i
    let i3 ← Array.index_usize a1 i
    let i4 ←
      lift (IScalar.cast_fromBool .I64 ((high < i1) || ((high = i2) && (low <
        i3))))
    let above1 ← lift (core.num.I64.wrapping_add above i4)
    ok (cont (iter1, above1))

/-- [pingo::round::{pingo::round::Rounder}::value]: loop 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.value_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 212#usize)
  (a1 : Array Std.I64 212#usize) (high : Std.I64) (low : Std.I64)
  (above : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, above1) => round.Rounder.value_loop.body a a1 high low iter1
      above1)
    (iter, above)

/-- [pingo::round::{pingo::round::Rounder}::value]:
    Source: 'glaze/shared/src/round.rs' -/
def _root_.pingo.round.Rounder.value
  (self : round.Rounder) (u : Std.U128) : Result (Std.I64 × Std.U64) := do
  let (_, b) ← lift (core.num.U128.overflowing_sub u self.below)
  let i ← lift (UScalar.cast_fromBool .U64 b)
  let i1 ← core.hint.black_box i
  let minus ← core.num.U64.wrapping_neg i1
  let i2 ← self.all - 1#u128
  let mirror ← lift (core.num.U128.wrapping_sub i2 u)
  let i3 ← u >>> 64#i32
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← u >>> 64#i32
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← mirror >>> 64#i32
  let i8 ← lift (UScalar.cast .U64 i7)
  let i9 ← lift (i6 ^^^ i8)
  let i10 ← lift (minus &&& i9)
  let high ← lift (i4 ^^^ i10)
  let i11 ← lift (UScalar.cast .U64 u)
  let i12 ← lift (UScalar.cast .U64 u)
  let i13 ← lift (UScalar.cast .U64 mirror)
  let i14 ← lift (i12 ^^^ i13)
  let i15 ← lift (minus &&& i14)
  let low ← lift (i11 ^^^ i15)
  let i16 ← round.TOP
  let i17 ← lift (high ^^^ i16)
  let high1 ← lift (UScalar.hcast .I64 i17)
  let i18 ← round.TOP
  let i19 ← lift (low ^^^ i18)
  let low1 ← lift (UScalar.hcast .I64 i19)
  let above ←
    round.Rounder.value_loop { start := 0#usize, «end» := round.PLACES }
      self.high self.low high1 low1 0#i64
  let i20 ← core.num.I64.wrapping_neg above
  let i21 ← i20 >>> 63#i32
  let i22 ← lift (IScalar.hcast .U64 i21)
  let inside ← core.hint.black_box i22
  let i23 ← lift (UScalar.hcast .I64 round.PLACES)
  let y ← lift (core.num.I64.wrapping_sub i23 above)
  let i24 ← lift (UScalar.hcast .I64 minus)
  let i25 ← lift (y ^^^ i24)
  let i26 ← lift (UScalar.hcast .I64 minus)
  let i27 ← lift (core.num.I64.wrapping_sub i25 i26)
  ok (i27, inside)

/-- [pingo::round::mul]:
    Source: 'glaze/shared/src/round.rs' -/
def _root_.pingo.round.mul (a : Std.U128) (b : Std.U128) : Result Std.U128 := do
  let i ← lift (UScalar.cast .U64 a)
  let a0 ← lift (UScalar.cast .U128 i)
  let i1 ← a >>> 64#i32
  let a1 ← lift (UScalar.cast .U64 i1)
  let i2 ← lift (UScalar.cast .U64 b)
  let b0 ← lift (UScalar.cast .U128 i2)
  let i3 ← b >>> 64#i32
  let b1 ← lift (UScalar.cast .U64 i3)
  let i4 ← lift (UScalar.cast .U128 a1)
  let i5 ← lift (core.num.U128.wrapping_mul i4 b0)
  let i6 ← lift (UScalar.cast .U128 b1)
  let i7 ← lift (core.num.U128.wrapping_mul a0 i6)
  let cross ← lift (core.num.U128.wrapping_add i5 i7)
  let i8 ← lift (core.num.U128.wrapping_mul a0 b0)
  let i9 ← i8 >>> 64#i32
  let middle ← lift (core.num.U128.wrapping_add cross i9)
  let i10 ← lift (core.num.U64.wrapping_mul a1 b1)
  let i11 ← lift (UScalar.cast .U128 i10)
  let i12 ← i11 <<< 48#i32
  let i13 ← middle >>> 16#i32
  ok (core.num.U128.wrapping_add i12 i13)

/-- [pingo::round::KEEP]
    Source: 'glaze/shared/src/round.rs' -/
@[global_simps, irreducible]
def _root_.pingo.round.KEEP : Array Std.U128 22#usize :=
  Array.make 22#usize [
    503709246968708096794221#u128, 503709246968708096794221#u128,
    251854623484354048397110#u128, 83951541161451349465703#u128,
    20987885290362837366425#u128, 4197577058072567473285#u128,
    699596176345427912214#u128, 99942310906489701744#u128,
    12492788863311212718#u128, 1388087651479023635#u128,
    138808765147902363#u128, 12618978649809305#u128, 1051581554150775#u128,
    80890888780828#u128, 5777920627202#u128, 385194708480#u128,
    24074669280#u128, 1416157016#u128, 78675389#u128, 4140809#u128,
    207040#u128, 9859#u128
    ]

/-- [pingo::round::keep]: loop body 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.keep_loop0.body
  (y : Array Std.I64 4#usize) (f : Array Std.I128 4#usize)
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U128 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    4#usize)) (Array Std.U128 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some l =>
    let i ← Array.index_usize y l
    let y1 ← lift (IScalar.cast .I128 i)
    let i1 ← Array.index_usize f l
    let i2 ← lift (IScalar.cast .I64 i1)
    let f1 ← lift (IScalar.cast .I128 i2)
    let i3 ← lift (core.num.I128.wrapping_mul f1 f1)
    let i4 ← core.num.I128.wrapping_neg i3
    let square ← i4 >>> 57#i32
    let i5 ← lift (core.num.I128.wrapping_mul y1 f1)
    let i6 ← i5 <<< 8#i32
    let i7 ← lift (core.num.I128.wrapping_add i6 square)
    let i8 ← 897#i128 <<< 69#i32
    let i9 ← lift (core.num.I128.wrapping_add i7 i8)
    let i10 ← lift (IScalar.hcast .U128 i9)
    let a ← Array.update x l i10
    ok (cont (iter1, a))

/-- [pingo::round::keep]: loop 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.keep_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I64 4#usize)
  (f : Array Std.I128 4#usize) (x : Array Std.U128 4#usize) :
  Result (Array Std.U128 4#usize)
  := do
  loop
    (fun (iter1, x1) => round.keep_loop0.body y f iter1 x1)
    (iter, x)

/-- [pingo::round::keep]: loop body 2:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.keep_loop1_loop0.body
  (x : Array Std.U128 4#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (e : Array Std.U128 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    4#usize)) (Array Std.U128 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done e)
  | some l =>
    let i ← Array.index_usize round.KEEP k
    let i1 ← Array.index_usize e l
    let i2 ← Array.index_usize x l
    let i3 ← round.mul i1 i2
    let i4 ← lift (core.num.U128.wrapping_add i i3)
    let a ← Array.update e l i4
    ok (cont (iter1, a))

/-- [pingo::round::keep]: loop 2:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.keep_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.U128 4#usize)
  (e : Array Std.U128 4#usize) (k : Std.Usize) :
  Result (Array Std.U128 4#usize)
  := do
  loop
    (fun (iter1, e1) => round.keep_loop1_loop0.body x k iter1 e1)
    (iter, e)

/-- [pingo::round::keep]: loop body 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.keep_loop1.body
  (x : Array Std.U128 4#usize)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (e : Array Std.U128 4#usize) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × (Array Std.U128 4#usize)) (Array Std.U128 4#usize))
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done e)
  | some k =>
    let e1 ←
      round.keep_loop1_loop0 { start := 0#usize, «end» := stream.LANES } x e k
    ok (cont (iter1, e1))

/-- [pingo::round::keep]: loop 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.keep_loop1
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (x : Array Std.U128 4#usize) (e : Array Std.U128 4#usize) :
  Result (Array Std.U128 4#usize)
  := do
  loop
    (fun (iter1, e1) => round.keep_loop1.body x iter1 e1)
    (iter, e)

/-- [pingo::round::keep]:
    Source: 'glaze/shared/src/round.rs' -/
def _root_.pingo.round.keep
  (y : Array Std.I64 4#usize) (f : Array Std.I128 4#usize) :
  Result (Array Std.U128 4#usize)
  := do
  let x := Array.repeat 4#usize 0#u128
  let s ← lift (Array.to_slice round.KEEP)
  let i := Slice.len s
  let i1 ← i - 1#usize
  let i2 ← Array.index_usize round.KEEP i1
  let e := Array.repeat 4#usize i2
  let x1 ← round.keep_loop0 { start := 0#usize, «end» := stream.LANES } y f x
  let s1 ← lift (Array.to_slice round.KEEP)
  let i3 := Slice.len s1
  let i4 ← i3 - 1#usize
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := i4 }
  round.keep_loop1 iter x1 e

/-- [pingo::round::{pingo::round::Rounder}::tries]: loop body 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.tries_loop0.body
  (self : round.Rounder) (centres : Array Std.I128 4#usize)
  (words : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I64 4#usize)
  (z : Array Std.I64 4#usize) (f : Array Std.I128 4#usize)
  (inside : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    4#usize) × (Array Std.I64 4#usize) × (Array Std.I128 4#usize) × (Array
    Std.U64 4#usize)) ((Array Std.I64 4#usize) × (Array Std.I64 4#usize) ×
    (Array Std.I128 4#usize) × (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (y, z, f, inside))
  | some l =>
    let i ← Array.index_usize centres l
    let i1 ← 1#i128 <<< 63#i32
    let i2 ← lift (core.num.I128.wrapping_add i i1)
    let base ← i2 >>> 64#i32
    let i3 ← Array.index_usize centres l
    let i4 ← base <<< 64#i32
    let i5 ← lift (core.num.I128.wrapping_sub i3 i4)
    let a ← Array.update f l i5
    let a1 ← Slice.index_usize words 0#usize
    let i6 ← Array.index_usize a1 l
    let i7 ← lift (UScalar.cast .U128 i6)
    let i8 ← i7 <<< 64#i32
    let a2 ← Slice.index_usize words 1#usize
    let i9 ← Array.index_usize a2 l
    let i10 ← lift (UScalar.cast .U128 i9)
    let i11 ← lift (i8 ||| i10)
    let (i12, i13) ← round.Rounder.value self i11
    let y1 ← Array.update y l i12
    let a3 ← Array.update inside l i13
    let i14 ← lift (IScalar.cast .I64 base)
    let i15 ← Array.index_usize y1 l
    let i16 ← lift (core.num.I64.wrapping_add i14 i15)
    let a4 ← Array.update z l i16
    ok (cont (iter1, y1, a4, a, a3))

/-- [pingo::round::{pingo::round::Rounder}::tries]: loop 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.tries_loop0
  (iter : core.ops.range.Range Std.Usize) (self : round.Rounder)
  (centres : Array Std.I128 4#usize) (words : Slice (Array Std.U64 4#usize))
  (y : Array Std.I64 4#usize) (z : Array Std.I64 4#usize)
  (f : Array Std.I128 4#usize) (inside : Array Std.U64 4#usize) :
  Result ((Array Std.I64 4#usize) × (Array Std.I64 4#usize) × (Array Std.I128
    4#usize) × (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, y1, z1, f1, inside1) => round.Rounder.tries_loop0.body self
      centres words iter1 y1 z1 f1 inside1)
    (iter, y, z, f, inside)

/-- [pingo::round::{pingo::round::Rounder}::tries]: loop body 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.tries_loop1.body
  (coins : Array Std.U128 4#usize) (inside : Array Std.U64 4#usize)
  (chance : Array Std.U128 4#usize) (iter : core.ops.range.Range Std.Usize)
  (kept : Array Bool 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 4#usize))
    (Array Bool 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some l =>
    let i ← Array.index_usize coins l
    let i1 ← Array.index_usize chance l
    let i2 ← lift (core.num.U128.wrapping_sub i i1)
    let i3 ← i2 >>> 127#i32
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← Array.index_usize inside l
    let i6 ← lift (i4 &&& i5)
    let b ← ct.open core.core.marker.CopyBool (i6 != 0#u64)
    let a ← Array.update kept l b
    ok (cont (iter1, a))

/-- [pingo::round::{pingo::round::Rounder}::tries]: loop 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.tries_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : Array Std.U128 4#usize)
  (inside : Array Std.U64 4#usize) (chance : Array Std.U128 4#usize)
  (kept : Array Bool 4#usize) :
  Result (Array Bool 4#usize)
  := do
  loop
    (fun (iter1, kept1) => round.Rounder.tries_loop1.body coins inside chance
      iter1 kept1)
    (iter, kept)

/-- [pingo::round::{pingo::round::Rounder}::tries]:
    Source: 'glaze/shared/src/round.rs' -/
def _root_.pingo.round.Rounder.tries
  (self : round.Rounder) (centres : Array Std.I128 4#usize)
  (words : Slice (Array Std.U64 4#usize)) (coins : Array Std.U128 4#usize) :
  Result ((Array Std.I64 4#usize) × (Array Bool 4#usize))
  := do
  let y := Array.repeat 4#usize 0#i64
  let z := Array.repeat 4#usize 0#i64
  let f := Array.repeat 4#usize 0#i128
  let inside := Array.repeat 4#usize 0#u64
  let (y1, z1, f1, inside1) ←
    round.Rounder.tries_loop0 { start := 0#usize, «end» := stream.LANES } self
      centres words y z f inside
  let chance ← round.keep y1 f1
  let kept := Array.repeat 4#usize false
  let kept1 ←
    round.Rounder.tries_loop1 { start := 0#usize, «end» := stream.LANES } coins
      inside1 chance kept
  ok (z1, kept1)

/-- [pingo::round::{pingo::round::Rounder}::all]: loop body 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.impl.all_loop0.body
  (iter : core.ops.range.Range Std.Usize) (line : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done line)
  | some p => let line1 ← alloc.vec.Vec.push line p
              ok (cont (iter1, line1))

/-- [pingo::round::{pingo::round::Rounder}::all]: loop 0:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.impl.all_loop0
  (iter : core.ops.range.Range Std.Usize) (line : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, line1) => round.Rounder.impl.all_loop0.body iter1 line1)
    (iter, line)

/-- [pingo::round::{pingo::round::Rounder}::all]: loop body 2:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.impl.all_loop1_loop0.body
  (centres : Slice (Array Std.I128 256#usize))
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (line : alloc.vec.Vec Std.Usize) («at» : Std.Usize) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 4#usize)
  (coins : Array Std.U128 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    4#usize) × (Array Std.U128 4#usize)) ((Array Std.I128 4#usize) × (Array
    Std.U128 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, coins))
  | some l =>
    let i ← «at» + l
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        line i
    let i2 ← i1 / 256#usize
    let i3 ← «at» + l
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        line i3
    let i5 ← i4 % 256#usize
    let a ← Slice.index_usize centres i2
    let i6 ← Array.index_usize a i5
    let a1 ← Array.update c l i6
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        block
    let i7 ← n / 4#usize
    let i8 ← 15#usize + i7
    let a3 ← Array.index_usize a2 i8
    let i9 ← Array.index_usize a3 l
    let i10 ← n % 4#usize
    let i11 ← 16#usize * i10
    let i12 ← i9 >>> i11
    let top ← lift (UScalar.cast .U16 i12)
    let i13 ← lift (UScalar.cast .U128 top)
    let i14 ← i13 <<< 64#i32
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        block
    let i15 ← 3#usize * n
    let i16 ← i15 + 2#usize
    let a5 ← Array.index_usize a4 i16
    let i17 ← Array.index_usize a5 l
    let i18 ← lift (UScalar.cast .U128 i17)
    let i19 ← lift (i14 ||| i18)
    let a6 ← Array.update coins l i19
    ok (cont (iter1, a1, a6))

/-- [pingo::round::{pingo::round::Rounder}::all]: loop 2:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.impl.all_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (centres : Slice (Array Std.I128 256#usize))
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (line : alloc.vec.Vec Std.Usize) («at» : Std.Usize)
  (c : Array Std.I128 4#usize) (coins : Array Std.U128 4#usize) (n : Std.Usize)
  :
  Result ((Array Std.I128 4#usize) × (Array Std.U128 4#usize))
  := do
  loop
    (fun (iter1, c1, coins1) => round.Rounder.impl.all_loop1_loop0.body centres
      block line «at» n iter1 c1 coins1)
    (iter, c, coins)

/-- [pingo::round::{pingo::round::Rounder}::all]: loop body 3:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.impl.all_loop1_loop1.body
  («at» : Std.Usize) (z : Array Std.I64 4#usize) (kept : Array Bool 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I64 256#usize)) (line : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize)) × (alloc.vec.Vec Std.Usize)) ((Slice (Array Std.I64 256#usize))
    × (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, line))
  | some l =>
    let i ← «at» + l
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        line i
    let b ← Array.index_usize kept l
    if b
    then
      let i1 ← Array.index_usize z l
      let i2 ← p / 256#usize
      let i3 ← p % 256#usize
      let (a, index_mut_back) ← Slice.index_mut_usize out i2
      let a1 ← Array.update a i3 i1
      let s := index_mut_back a1
      ok (cont (iter1, s, line))
    else let line1 ← alloc.vec.Vec.push line p
         ok (cont (iter1, out, line1))

/-- [pingo::round::{pingo::round::Rounder}::all]: loop 3:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.impl.all_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.I64 256#usize)) (line : alloc.vec.Vec Std.Usize)
  («at» : Std.Usize) (z : Array Std.I64 4#usize) (kept : Array Bool 4#usize) :
  Result ((Slice (Array Std.I64 256#usize)) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, out1, line1) => round.Rounder.impl.all_loop1_loop1.body «at» z
      kept iter1 out1 line1)
    (iter, out, line)

/-- [pingo::round::{pingo::round::Rounder}::all]: loop body 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop_body]
def _root_.pingo.round.Rounder.impl.all_loop1.body
  (self : round.Rounder) (centres : Slice (Array Std.I128 256#usize))
  (out : Slice (Array Std.I64 256#usize)) (four : stream.Four)
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (line : alloc.vec.Vec Std.Usize) («at» : Std.Usize) (turn : Std.Usize) :
  Result (ControlFlow ((Slice (Array Std.I64 256#usize)) × stream.Four ×
    (zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize)) ×
    (alloc.vec.Vec Std.Usize) × Std.Usize × Std.Usize) (Slice (Array Std.I64
    256#usize)))
  := do
  let i := alloc.vec.Vec.len line
  if «at» < i
  then
    let i1 ← turn % 5#usize
    let (four1, block1) ←
      if i1 = 0#usize
      then
        do
        let (a, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
            4#usize (zeroize.Zeroize.Blanket
            U64.Insts.ZeroizeDefaultIsZeroes))) block
        let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
        let (s1, four2) ← stream.Four.block four
        let s2 ←
          core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 4#usize
            core.marker.CopyU64) s s1
        let a1 := to_slice_mut_back s2
        let block2 := deref_mut_back a1
        ok (four2, block2)
      else ok (four, block)
    let i2 := alloc.vec.Vec.len line
    let i3 ← i2 - «at»
    let count ←
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize stream.LANES i3
    let c := Array.repeat 4#usize 0#i128
    let coins := Array.repeat 4#usize 0#u128
    let n ← turn % 5#usize
    let (c1, coins1) ←
      round.Rounder.impl.all_loop1_loop0 { start := 0#usize, «end» := count }
        centres block1 line «at» c coins n
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 17#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)))
        block1
    let i4 ← 3#usize * n
    let i5 ← 3#usize * n
    let i6 ← i5 + 2#usize
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice (Array Std.U64 4#usize))) a
        { start := i4, «end» := i6 }
    let (z, kept) ← round.Rounder.tries self c1 s coins1
    let (out1, line1) ←
      round.Rounder.impl.all_loop1_loop1 { start := 0#usize, «end» := count }
        out line «at» z kept
    let at1 ← «at» + count
    let turn1 ← turn + 1#usize
    ok (cont (out1, four1, block1, line1, at1, turn1))
  else ok (done out)

/-- [pingo::round::{pingo::round::Rounder}::all]: loop 1:
    Source: 'glaze/shared/src/round.rs' -/
@[rust_loop]
def _root_.pingo.round.Rounder.impl.all_loop1
  (self : round.Rounder) (centres : Slice (Array Std.I128 256#usize))
  (out : Slice (Array Std.I64 256#usize)) (four : stream.Four)
  (block : zeroize.Zeroizing (Array (Array Std.U64 4#usize) 17#usize))
  (line : alloc.vec.Vec Std.Usize) («at» : Std.Usize) (turn : Std.Usize) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (out1, four1, block1, line1, at1, turn1) =>
      round.Rounder.impl.all_loop1.body self centres out1 four1 block1 line1
      at1 turn1)
    (out, four, block, line, «at», turn)

/-- [pingo::round::{pingo::round::Rounder}::all]:
    Source: 'glaze/shared/src/round.rs' -/
def _root_.pingo.round.Rounder.impl.all
  (self : round.Rounder) (seed : Array Std.U8 64#usize)
  (centres : Slice (Array Std.I128 256#usize))
  (out : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let four ← stream.Four.private (Rust.toStr "pingo/round") seed
  let a := Array.repeat 4#usize 0#u64
  let a1 := Array.repeat 17#usize a
  let block ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 17#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) a1
  let i ← 2#usize * 256#usize
  let i1 := Slice.len centres
  let i2 ← i * i1
  let line := alloc.vec.Vec.with_capacity Std.Usize i2
  let i3 := Slice.len centres
  let i4 ← 256#usize * i3
  let line1 ←
    round.Rounder.impl.all_loop0 { start := 0#usize, «end» := i4 } line
  round.Rounder.impl.all_loop1 self centres out four block line1 0#usize
    0#usize

end pingo
