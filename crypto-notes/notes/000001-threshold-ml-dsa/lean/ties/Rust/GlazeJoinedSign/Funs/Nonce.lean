-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::nonce::REACH]
    Source: 'glaze/joined/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.nonce.REACH : Std.Usize := 224#usize

/-- [glaze_joined::nonce::PLACES]
    Source: 'glaze/joined/src/nonce.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.nonce.PLACES : Result Std.Usize := do
  let i ← 2#usize * nonce.REACH
  i + 1#usize

/-- [glaze_joined::nonce::SMALL]
    Source: 'glaze/joined/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.nonce.SMALL : Std.Usize := 212#usize

/-- [glaze_joined::nonce::SERIES]
    Source: 'glaze/joined/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.nonce.SERIES : Std.U32 := 112#u32

/-- [glaze_joined::nonce::DOWN]
    Source: 'glaze/joined/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.nonce.DOWN : Std.U32 := 16#u32

/-- [glaze_joined::nonce::LIMB]
    Source: 'glaze/joined/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.nonce.LIMB : Std.U32 := 27#u32

/-- [glaze_joined::nonce::under]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.under (a : Std.U128) (b : Std.U128) : Result Std.U128 := do
  let (_, b1) ← lift (core.num.U128.overflowing_sub a b)
  let i ← lift (UScalar.cast_fromBool .U64 b1)
  let i1 ← core.hint.black_box i
  let i2 ← lift (UScalar.cast .U128 i1)
  ok (core.num.U128.wrapping_sub 0#u128 i2)

/-- [glaze_joined::nonce::minus]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.minus (x : Std.I128) : Result Std.I128 := do
  let i ← x >>> 127#i32
  let i1 ← lift (IScalar.cast .I64 i)
  let i2 ← core.hint.black_box i1
  ok (IScalar.cast .I128 i2)

/-- [glaze_joined::nonce::mul_series]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.mul_series (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let i ← lift (IScalar.hcast .U128 a)
  let i1 ← lift (IScalar.hcast .U128 b)
  let (hi, lo) ← glaze.fixed.wide_mul i i1
  let i2 ← nonce.minus a
  let i3 ← lift (i2 &&& b)
  let i4 ← lift (IScalar.hcast .U128 i3)
  let i5 ← lift (core.num.U128.wrapping_sub hi i4)
  let i6 ← nonce.minus b
  let i7 ← lift (i6 &&& a)
  let i8 ← lift (IScalar.hcast .U128 i7)
  let hi1 ← lift (core.num.U128.wrapping_sub i5 i8)
  let i9 ← 128#u32 - nonce.SERIES
  let i10 ← hi1 <<< i9
  let i11 ← lo >>> nonce.SERIES
  let i12 ← lift (i10 ||| i11)
  ok (UScalar.hcast .I128 i12)

/-- [glaze_joined::nonce::clenshaw]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.clenshaw_loop.body
  (c : Slice Std.I128) (t : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (b : Array Std.I128 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    2#usize)) (Array Std.I128 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done b)
  | some i =>
    let i1 := Slice.len c
    let i2 ← i1 - i
    let i3 ← Slice.index_usize c i2
    let i4 ← t <<< 1#i32
    let i5 ← Array.index_usize b 0#usize
    let i6 ← nonce.mul_series i4 i5
    let i7 ← lift (core.num.I128.wrapping_add i3 i6)
    let i8 ← Array.index_usize b 1#usize
    let i9 ← lift (core.num.I128.wrapping_sub i7 i8)
    let i10 ← Array.index_usize b 0#usize
    ok (cont (iter1, Array.make 2#usize [ i9, i10 ]))

/-- [glaze_joined::nonce::clenshaw]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.clenshaw_loop
  (iter : core.ops.range.Range Std.Usize) (c : Slice Std.I128) (t : Std.I128)
  (b : Array Std.I128 2#usize) :
  Result (Array Std.I128 2#usize)
  := do
  loop
    (fun (iter1, b1) => nonce.clenshaw_loop.body c t iter1 b1)
    (iter, b)

/-- [glaze_joined::nonce::clenshaw]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.clenshaw (c : Slice Std.I128) (t : Std.I128) : Result Std.I128 := do
  let b := Array.repeat 2#usize 0#i128
  let i := Slice.len c
  let b1 ← nonce.clenshaw_loop { start := 1#usize, «end» := i } c t b
  let i1 ← Slice.index_usize c 0#usize
  let i2 ← Array.index_usize b1 0#usize
  let i3 ← nonce.mul_series t i2
  let i4 ← lift (core.num.I128.wrapping_add i1 i3)
  let i5 ← Array.index_usize b1 1#usize
  ok (core.num.I128.wrapping_sub i4 i5)

/-- [glaze_joined::nonce::keep]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.keep (t : Std.I128) : Result Std.I128 := do
  let s ← lift (Array.to_slice glaze.tables.KEEP)
  nonce.clenshaw s t

/-- [glaze_joined::nonce::chance]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.chance
  (place1 : Std.U64) (f : Std.I128) (square : Std.I128) : Result Std.I128 := do
  let i ← lift (UScalar.hcast .I128 place1)
  let i1 ← lift (UScalar.hcast .I128 nonce.REACH)
  let y ← lift (core.num.I128.wrapping_sub i i1)
  let i2 ← y <<< 1#i32
  let i3 ← lift (core.num.I128.wrapping_mul i2 f)
  let i4 ← lift (core.num.I128.wrapping_sub i3 square)
  let i5 ← nonce.SERIES - glaze.fixed.FRAC
  let i6 ← i5 - 8#u32
  let t ← i4 <<< i6
  let i7 ← nonce.keep t
  let i8 ← nonce.SERIES - glaze.fixed.FRAC
  let i9 ← i7 >>> i8
  let i10 ← lift (UScalar.hcast .I128 place1)
  let i11 ← nonce.PLACES
  let i12 ← lift (UScalar.hcast .I128 i11)
  let i13 ← lift (core.num.I128.wrapping_sub i10 i12)
  let i14 ← nonce.minus i13
  ok (i9 &&& i14)

/-- [glaze_joined::nonce::word]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.word
  (b : Array Std.U8 24#usize) («at» : Std.Usize) : Result Std.U64 := do
  let w := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let i ← «at» + 8#usize
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) b
      { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let w1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes w1)

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::new]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.Rounder.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.U64 212#usize)
  (low : Array Std.U64 212#usize) (large : Array Std.U128 12#usize)
  (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    212#usize) × (Array Std.U64 212#usize) × (Array Std.U128 12#usize) ×
    Std.U128) ((Array Std.U64 212#usize) × (Array Std.U64 212#usize) × (Array
    Std.U128 12#usize) × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (high, low, large, sum))
  | some i =>
    let i1 ← nonce.REACH - i
    let i2 ← Array.index_usize glaze.tables.ROUND i1
    let sum1 ← sum + i2
    if i < nonce.SMALL
    then
      let i3 ← sum1 >>> 63#i32
      let i4 ← lift (UScalar.cast .U64 i3)
      let i5 ← lift (UScalar.cast .U64 sum1)
      let i6 ← core.num.U64.MAX >>> 1#i32
      let i7 ← lift (i5 &&& i6)
      let a ← Array.update high i i4
      let a1 ← Array.update low i i7
      ok (cont (iter1, a, a1, large, sum1))
    else
      let i3 ← i - nonce.SMALL
      let a ← Array.update large i3 sum1
      ok (cont (iter1, high, low, a, sum1))

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::new]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.Rounder.new_loop
  (iter : core.ops.range.Range Std.Usize) (high : Array Std.U64 212#usize)
  (low : Array Std.U64 212#usize) (large : Array Std.U128 12#usize)
  (sum : Std.U128) :
  Result ((Array Std.U64 212#usize) × (Array Std.U64 212#usize) × (Array
    Std.U128 12#usize) × Std.U128)
  := do
  loop
    (fun (iter1, high1, low1, large1, sum1) => nonce.Rounder.new_loop.body
      iter1 high1 low1 large1 sum1)
    (iter, high, low, large, sum)

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::new]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.Rounder.new : Result nonce.Rounder := do
  let high := Array.repeat 212#usize 0#u64
  let low := Array.repeat 212#usize 0#u64
  let large := Array.repeat 12#usize 0#u128
  let (high1, low1, large1, sum) ←
    nonce.Rounder.new_loop { start := 0#usize, «end» := nonce.REACH } high low
      large 0#u128
  let i ← 2#u128 * sum
  let i1 ← Array.index_usize glaze.tables.ROUND 0#usize
  let i2 ← i + i1
  ok { high := high1, low := low1, large := large1, total := i2 }

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::above]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.Rounder.above_loop0.body
  (self : nonce.Rounder) (h : Std.U64) (l : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (count : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64)
    (nonce.Rounder × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, count))
  | some i =>
    let i1 ← Array.index_usize self.low i
    let i2 ← lift (core.num.U64.wrapping_sub l i1)
    let borrow ← i2 >>> 63#i32
    let i3 ← Array.index_usize self.high i
    let i4 ← lift (core.num.U64.wrapping_sub h i3)
    let i5 ← lift (core.num.U64.wrapping_sub i4 borrow)
    let i6 ← i5 >>> 63#i32
    let count1 ← lift (core.num.U64.wrapping_add count i6)
    ok (cont (iter1, count1))

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::above]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.Rounder.above_loop0
  (iter : core.ops.range.Range Std.Usize) (self : nonce.Rounder) (h : Std.U64)
  (l : Std.U64) (count : Std.U64) :
  Result (nonce.Rounder × Std.U64)
  := do
  loop
    (fun (iter1, count1) => nonce.Rounder.above_loop0.body self h l iter1
      count1)
    (iter, count)

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::above]: loop body 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.Rounder.above_loop1.body
  (self : nonce.Rounder) (u : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (count : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let i1 ← Array.index_usize self.large i
    let (_, b) ← lift (core.num.U128.overflowing_sub u i1)
    let i2 ← lift (UScalar.cast_fromBool .U64 b)
    let count1 ← lift (core.num.U64.wrapping_add count i2)
    ok (cont (iter1, count1))

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::above]: loop 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.Rounder.above_loop1
  (iter : core.ops.range.Range Std.Usize) (self : nonce.Rounder) (u : Std.U128)
  (count : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, count1) => nonce.Rounder.above_loop1.body self u iter1 count1)
    (iter, count)

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::above]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.Rounder.above
  (self : nonce.Rounder) (u : Std.U128) : Result Std.U64 := do
  let i ← 1#u128 <<< 126#i32
  let i1 ← nonce.under u i
  let i2 ← lift (~~~ i1)
  let cut ← lift (u ||| i2)
  let i3 ← cut >>> 63#i32
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← core.num.U64.MAX >>> 1#i32
  let h ← lift (i4 &&& i5)
  let i6 ← lift (UScalar.cast .U64 cut)
  let i7 ← core.num.U64.MAX >>> 1#i32
  let l ← lift (i6 &&& i7)
  let (self1, count) ←
    nonce.Rounder.above_loop0 { start := 0#usize, «end» := nonce.SMALL } self h
      l 0#u64
  let i8 ← nonce.REACH - nonce.SMALL
  nonce.Rounder.above_loop1 { start := 0#usize, «end» := i8 } self1 u count

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::place]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.Rounder.place
  (self : nonce.Rounder) (u : Std.U128) : Result Std.U64 := do
  let i ← nonce.REACH - nonce.SMALL
  let i1 ← i - 1#usize
  let i2 ← Array.index_usize self.large i1
  let lower ← nonce.under u i2
  let named ← nonce.under u self.total
  let i3 ← lift (u &&& lower)
  let i4 ← lift (core.num.U128.wrapping_sub self.total 1#u128)
  let i5 ← lift (core.num.U128.wrapping_sub i4 u)
  let i6 ← lift (~~~ lower)
  let i7 ← lift (i5 &&& i6)
  let i8 ← lift (i3 ||| i7)
  let above ← nonce.Rounder.above self i8
  let i9 ← lift (UScalar.cast .U64 nonce.REACH)
  let i10 ← lift (UScalar.cast .U64 lower)
  let i11 ← lift (above ^^^ i10)
  let i12 ← lift (UScalar.cast .U64 lower)
  let i13 ← lift (core.num.U64.wrapping_sub i11 i12)
  let place1 ← lift (core.num.U64.wrapping_add i9 i13)
  let i14 ← lift (UScalar.cast .U64 named)
  let i15 ← lift (place1 &&& i14)
  let i16 ← nonce.PLACES
  let i17 ← lift (UScalar.cast .U64 i16)
  let i18 ← lift (~~~ named)
  let i19 ← lift (UScalar.cast .U64 i18)
  let i20 ← lift (i17 &&& i19)
  ok (i15 ||| i20)

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::round]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.Rounder.round_loop.body
  (self : nonce.Rounder) (f : Std.I128) (square : Std.I128)
  (d : glaze.draw.Draw) (b : Array Std.U8 24#usize) :
  Result (ControlFlow (glaze.draw.Draw × (Array Std.U8 24#usize))
    (glaze.draw.Draw × Std.U64))
  := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let b1 := to_slice_mut_back s1
  let i ← nonce.word b1 0#usize
  let i1 ← lift (UScalar.cast .U128 i)
  let i2 ← i1 <<< 64#i32
  let i3 ← nonce.word b1 8#usize
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← lift (i2 ||| i4)
  let place1 ← nonce.Rounder.place self i5
  let i6 ← nonce.word b1 16#usize
  let i7 ← lift (UScalar.hcast .I128 i6)
  let i8 ← nonce.chance place1 f square
  let b2 ← ct.open core.core.marker.CopyBool (i7 < i8)
  if b2
  then ok (done (d1, place1))
  else ok (cont (d1, b1))

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::round]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.Rounder.round_loop
  (self : nonce.Rounder) (d : glaze.draw.Draw) (f : Std.I128)
  (square : Std.I128) (b : Array Std.U8 24#usize) :
  Result (glaze.draw.Draw × Std.U64)
  := do
  loop
    (fun (d1, b1) => nonce.Rounder.round_loop.body self f square d1 b1)
    (d, b)

/-- [glaze_joined::nonce::{glaze_joined::nonce::Rounder}::round]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.Rounder.round
  (self : nonce.Rounder) (d : glaze.draw.Draw) (c : Std.I128) :
  Result (Std.I64 × glaze.draw.Draw)
  := do
  let i ← glaze.fixed.ONE
  let i1 ← i / 2#i128
  let i2 ← lift (core.num.I128.wrapping_add c i1)
  let base ← i2 >>> glaze.fixed.FRAC
  let i3 ← base <<< glaze.fixed.FRAC
  let f ← lift (core.num.I128.wrapping_sub c i3)
  let square ← glaze.fixed.mul f f
  let b := Array.repeat 24#usize 0#u8
  let (d1, place1) ← nonce.Rounder.round_loop self d f square b
  let i4 ← lift (UScalar.hcast .I128 place1)
  let i5 ← lift (core.num.I128.wrapping_add base i4)
  let i6 ← lift (UScalar.hcast .I128 nonce.REACH)
  let i7 ← lift (core.num.I128.wrapping_sub i5 i6)
  let i8 ← lift (IScalar.cast .I64 i7)
  ok (i8, d1)

/-- [glaze_joined::nonce::raised]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.raised (x : Std.I64) : Result Std.U64 := do
  let i ← lift (IScalar.hcast .U32 x)
  let i1 ← 1#u32 <<< 31#i32
  let i2 ← lift (i ^^^ i1)
  ok (UScalar.cast .U64 i2)

/-- [glaze_joined::nonce::add_product::WIDTH]
    Source: 'glaze/joined/src/nonce.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.nonce.add_product.WIDTH : Std.Usize := 16#usize

/-- [glaze_joined::nonce::add_product]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.add_product_loop0.body
  (a : Array Std.I64 256#usize) (b : Array Std.U64 512#usize)
  (iter : core.ops.range.Range Std.Usize) (up : Array Std.U64 256#usize)
  (both : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize) × Std.U64) ((Array Std.U64 256#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (up, both))
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← nonce.raised i1
    let up1 ← Array.update up i i2
    let i3 ← Array.index_usize up1 i
    let i4 ← lift (core.num.U64.wrapping_add both i3)
    let i5 ← Array.index_usize b i
    let both1 ← lift (core.num.U64.wrapping_add i4 i5)
    ok (cont (iter1, up1, both1))

/-- [glaze_joined::nonce::add_product]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.add_product_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (b : Array Std.U64 512#usize) (up : Array Std.U64 256#usize) (both : Std.U64)
  :
  Result ((Array Std.U64 256#usize) × Std.U64)
  := do
  loop
    (fun (iter1, up1, both1) => nonce.add_product_loop0.body a b iter1 up1
      both1)
    (iter, up, both)

/-- [glaze_joined::nonce::add_product]: loop body 3:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.add_product_loop1_loop0_loop0.body
  (up : Array Std.U64 256#usize) (i : Std.Usize) (part : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i1 ← Array.index_usize sum j
    let i2 ← Array.index_usize up i
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← Slice.index_usize part j
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← lift (UScalar.cast .U64 i6)
    let i8 ← lift (core.num.U64.wrapping_mul i4 i7)
    let i9 ← lift (core.num.U64.wrapping_add i1 i8)
    let a ← Array.update sum j i9
    ok (cont (iter1, a))

/-- [glaze_joined::nonce::add_product]: loop 3:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.add_product_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (up : Array Std.U64 256#usize)
  (sum : Array Std.U64 16#usize) (i : Std.Usize) (part : Slice Std.U64) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => nonce.add_product_loop1_loop0_loop0.body up i part
      iter1 sum1)
    (iter, sum)

/-- [glaze_joined::nonce::add_product]: loop body 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.add_product_loop1_loop0.body
  (b : Array Std.U64 512#usize) (up : Array Std.U64 256#usize)
  («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    16#usize)) (Array Std.U64 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← glaze.ring.N - i
    let i2 ← «from» * nonce.add_product.WIDTH
    let i3 ← i1 + i2
    let i4 ← glaze.ring.N - i
    let i5 ← «from» + 1#usize
    let i6 ← i5 * nonce.add_product.WIDTH
    let i7 ← i4 + i6
    let part ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) b
        { start := i3, «end» := i7 }
    let sum1 ←
      nonce.add_product_loop1_loop0_loop0
        { start := 0#usize, «end» := nonce.add_product.WIDTH } up sum i part
    ok (cont (iter1, sum1))

/-- [glaze_joined::nonce::add_product]: loop 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.add_product_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 512#usize)
  (up : Array Std.U64 256#usize) («from» : Std.Usize)
  (sum : Array Std.U64 16#usize) :
  Result (Array Std.U64 16#usize)
  := do
  loop
    (fun (iter1, sum1) => nonce.add_product_loop1_loop0.body b up «from» iter1
      sum1)
    (iter, sum)

/-- [glaze_joined::nonce::add_product]: loop body 4:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.add_product_loop1_loop1.body
  (b : Array Std.U64 512#usize) («from» : Std.Usize)
  (sum : Array Std.U64 16#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) (both : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize) × Std.U64) ((Array Std.I64 256#usize) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, both))
  | some j =>
    let i ← «from» * nonce.add_product.WIDTH
    let «at» ← i + j
    let i1 ← glaze.ring.N + «at»
    let i2 ← Array.index_usize b i1
    let i3 ← lift (core.num.U64.wrapping_add both i2)
    let i4 ← Array.index_usize b «at»
    let both1 ← lift (core.num.U64.wrapping_sub i3 i4)
    let i5 ← Array.index_usize out «at»
    let i6 ← Array.index_usize sum j
    let i7 ← both1 <<< 31#i32
    let i8 ← lift (core.num.U64.wrapping_sub i6 i7)
    let i9 ← lift (UScalar.hcast .I64 i8)
    let i10 ← lift (core.num.I64.wrapping_add i5 i9)
    let a ← Array.update out «at» i10
    ok (cont (iter1, a, both1))

/-- [glaze_joined::nonce::add_product]: loop 4:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.add_product_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 512#usize)
  (out : Array Std.I64 256#usize) (both : Std.U64) («from» : Std.Usize)
  (sum : Array Std.U64 16#usize) :
  Result ((Array Std.I64 256#usize) × Std.U64)
  := do
  loop
    (fun (iter1, out1, both1) => nonce.add_product_loop1_loop1.body b «from»
      sum iter1 out1 both1)
    (iter, out, both)

/-- [glaze_joined::nonce::add_product]: loop body 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.add_product_loop1.body
  (b : Array Std.U64 512#usize) (up : Array Std.U64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize)
  (both : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize) × Std.U64) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «from» =>
    let sum := Array.repeat 16#usize 0#u64
    let sum1 ←
      nonce.add_product_loop1_loop0 { start := 0#usize, «end» := glaze.ring.N }
        b up «from» sum
    let (out1, both1) ←
      nonce.add_product_loop1_loop1
        { start := 0#usize, «end» := nonce.add_product.WIDTH } b out both
        «from» sum1
    ok (cont (iter1, out1, both1))

/-- [glaze_joined::nonce::add_product]: loop 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.add_product_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U64 512#usize)
  (out : Array Std.I64 256#usize) (up : Array Std.U64 256#usize)
  (both : Std.U64) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1, both1) => nonce.add_product_loop1.body b up iter1 out1
      both1)
    (iter, out, both)

/-- [glaze_joined::nonce::add_product]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.add_product
  (a : Array Std.I64 256#usize) (b : Array Std.U64 512#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  let up := Array.repeat 256#usize 0#u64
  let (up1, both) ←
    nonce.add_product_loop0 { start := 0#usize, «end» := glaze.ring.N } a b up
      0#u64
  let i ← glaze.ring.N / nonce.add_product.WIDTH
  nonce.add_product_loop1 { start := 0#usize, «end» := i } b out up1 both

/-- [glaze_joined::nonce::adjoint]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.adjoint_loop.body
  (x : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    512#usize)) (Array Std.U64 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← glaze.ring.N - i
    let i2 ← Array.index_usize x i1
    let i3 ← nonce.raised i2
    let i4 ← glaze.ring.N - i
    let i5 ← Array.index_usize x i4
    let i6 ← core.num.I64.wrapping_neg i5
    let i7 ← nonce.raised i6
    let out1 ← Array.update out i i3
    let i8 ← glaze.ring.N + i
    let a ← Array.update out1 i8 i7
    ok (cont (iter1, a))

/-- [glaze_joined::nonce::adjoint]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.adjoint_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (out : Array Std.U64 512#usize) :
  Result (Array Std.U64 512#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.adjoint_loop.body x iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::adjoint]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.adjoint
  (x : Array Std.I64 256#usize) : Result (Array Std.U64 512#usize) := do
  let out := Array.repeat 512#usize 0#u64
  let i ← Array.index_usize x 0#usize
  let i1 ← core.num.I64.wrapping_neg i
  let i2 ← nonce.raised i1
  let i3 ← Array.index_usize x 0#usize
  let i4 ← nonce.raised i3
  let out1 ← Array.update out 0#usize i2
  let a ← Array.update out1 glaze.ring.N i4
  nonce.adjoint_loop { start := 1#usize, «end» := glaze.ring.N } x a

/-- [glaze_joined::nonce::limb]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.limb_loop.body
  (h : Array Std.I128 256#usize) (k : Std.U32) (mask : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    512#usize)) (Array Std.U64 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize h i
    let i2 ← k * nonce.LIMB
    let i3 ← i1 >>> i2
    let i4 ← lift (IScalar.cast .I64 i3)
    let x ← lift (i4 &&& mask)
    let i5 ← core.num.I64.wrapping_neg x
    let i6 ← nonce.raised i5
    let i7 ← nonce.raised x
    let out1 ← Array.update out i i6
    let i8 ← glaze.ring.N + i
    let a ← Array.update out1 i8 i7
    ok (cont (iter1, a))

/-- [glaze_joined::nonce::limb]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.limb_loop
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.I128 256#usize)
  (k : Std.U32) (out : Array Std.U64 512#usize) (mask : Std.I64) :
  Result (Array Std.U64 512#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.limb_loop.body h k mask iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::limb]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.limb
  (h : Array Std.I128 256#usize) (k : Std.U32) :
  Result (Array Std.U64 512#usize)
  := do
  let out := Array.repeat 512#usize 0#u64
  let mask ←
    if k = 3#u32
    then ok (-1)#i64
    else do
         let i ← 1#i64 <<< nonce.LIMB
         i - 1#i64
  nonce.limb_loop { start := 0#usize, «end» := glaze.ring.N } h k out mask

/-- [glaze_joined::nonce::mul_wide]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.mul_wide_loop0.body
  (a : Array Std.I128 256#usize) (b : Array Std.I128 256#usize)
  (iter : core.ops.range.Range Std.Usize) (size : Array Std.U128 256#usize)
  (sign1 : Array Std.I64 256#usize) (other : Array Std.U128 512#usize)
  (turned : Array Std.I64 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    256#usize) × (Array Std.I64 256#usize) × (Array Std.U128 512#usize) ×
    (Array Std.I64 512#usize)) ((Array Std.U128 256#usize) × (Array Std.I64
    256#usize) × (Array Std.U128 512#usize) × (Array Std.I64 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (size, sign1, other, turned))
  | some i =>
    let i1 ← Array.index_usize a i
    let s ← nonce.minus i1
    let i2 ← Array.index_usize b i
    let t ← nonce.minus i2
    let i3 ← Array.index_usize a i
    let i4 ← lift (i3 ^^^ s)
    let i5 ← lift (core.num.I128.wrapping_sub i4 s)
    let i6 ← lift (IScalar.hcast .U128 i5)
    let i7 ← lift (IScalar.cast .I64 s)
    let a1 ← Array.update size i i6
    let a2 ← Array.update sign1 i i7
    let i8 ← Array.index_usize b i
    let i9 ← lift (i8 ^^^ t)
    let i10 ← lift (core.num.I128.wrapping_sub i9 t)
    let m ← lift (IScalar.hcast .U128 i10)
    let i11 ← lift (~~~ t)
    let i12 ← lift (IScalar.cast .I64 i11)
    let i13 ← lift (IScalar.cast .I64 t)
    let other1 ← Array.update other i m
    let i14 ← glaze.ring.N + i
    let a3 ← Array.update other1 i14 m
    let turned1 ← Array.update turned i i12
    let i15 ← glaze.ring.N + i
    let a4 ← Array.update turned1 i15 i13
    ok (cont (iter1, a1, a2, a3, a4))

/-- [glaze_joined::nonce::mul_wide]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.mul_wide_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I128 256#usize)
  (b : Array Std.I128 256#usize) (size : Array Std.U128 256#usize)
  (sign1 : Array Std.I64 256#usize) (other : Array Std.U128 512#usize)
  (turned : Array Std.I64 512#usize) :
  Result ((Array Std.U128 256#usize) × (Array Std.I64 256#usize) × (Array
    Std.U128 512#usize) × (Array Std.I64 512#usize))
  := do
  loop
    (fun (iter1, size1, sign2, other1, turned1) => nonce.mul_wide_loop0.body a
      b iter1 size1 sign2 other1 turned1)
    (iter, size, sign1, other, turned)

/-- [glaze_joined::nonce::mul_wide]: loop body 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.mul_wide_loop1_loop0.body
  (size : Array Std.U128 256#usize) (sign1 : Array Std.I64 256#usize)
  (other : Array Std.U128 512#usize) (turned : Array Std.I64 512#usize)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (sum : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize size i
    let i2 ← glaze.ring.N + j
    let i3 ← i2 - i
    let i4 ← Array.index_usize other i3
    let (hi, lo) ← glaze.fixed.wide_mul i1 i4
    let i5 ← glaze.ring.WIDE - 1#u32
    let i6 ← 1#u128 <<< i5
    let (lo1, carry) ← lift (core.num.U128.overflowing_add lo i6)
    let i7 ← lift (UScalar.cast_fromBool .U128 carry)
    let i8 ← lift (core.num.U128.wrapping_add hi i7)
    let i9 ← 128#u32 - glaze.ring.WIDE
    let i10 ← i8 <<< i9
    let i11 ← lo1 >>> glaze.ring.WIDE
    let term ← lift (i10 ||| i11)
    let i12 ← Array.index_usize sign1 i
    let i13 ← glaze.ring.N + j
    let i14 ← i13 - i
    let i15 ← Array.index_usize turned i14
    let i16 ← lift (i12 ^^^ i15)
    let i17 ← lift (IScalar.cast .I128 i16)
    let s ← lift (IScalar.hcast .U128 i17)
    let i18 ← lift (term ^^^ s)
    let i19 ← lift (core.num.U128.wrapping_sub i18 s)
    let sum1 ← lift (core.num.U128.wrapping_add sum i19)
    ok (cont (iter1, sum1))

/-- [glaze_joined::nonce::mul_wide]: loop 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.mul_wide_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (size : Array Std.U128 256#usize)
  (sign1 : Array Std.I64 256#usize) (other : Array Std.U128 512#usize)
  (turned : Array Std.I64 512#usize) (j : Std.Usize) (sum : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, sum1) => nonce.mul_wide_loop1_loop0.body size sign1 other
      turned j iter1 sum1)
    (iter, sum)

/-- [glaze_joined::nonce::mul_wide]: loop body 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.mul_wide_loop1.body
  (size : Array Std.U128 256#usize) (sign1 : Array Std.I64 256#usize)
  (other : Array Std.U128 512#usize) (turned : Array Std.I64 512#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let sum ←
      nonce.mul_wide_loop1_loop0 { start := 0#usize, «end» := glaze.ring.N }
        size sign1 other turned j 0#u128
    let i ← lift (UScalar.hcast .I128 sum)
    let a ← Array.update out j i
    ok (cont (iter1, a))

/-- [glaze_joined::nonce::mul_wide]: loop 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.mul_wide_loop1
  (iter : core.ops.range.Range Std.Usize) (size : Array Std.U128 256#usize)
  (sign1 : Array Std.I64 256#usize) (other : Array Std.U128 512#usize)
  (turned : Array Std.I64 512#usize) (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.mul_wide_loop1.body size sign1 other turned
      iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::mul_wide]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.mul_wide
  (a : Array Std.I128 256#usize) (b : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let size := Array.repeat 256#usize 0#u128
  let sign1 := Array.repeat 256#usize 0#i64
  let other := Array.repeat 512#usize 0#u128
  let turned := Array.repeat 512#usize 0#i64
  let (size1, sign2, other1, turned1) ←
    nonce.mul_wide_loop0 { start := 0#usize, «end» := glaze.ring.N } a b size
      sign1 other turned
  let out := Array.repeat 256#usize 0#i128
  nonce.mul_wide_loop1 { start := 0#usize, «end» := glaze.ring.N } size1 sign2
    other1 turned1 out

/-- [glaze_joined::nonce::{glaze_joined::nonce::Ratio}::new]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.Ratio.new (c : Std.U128) (d : Std.U128) : Result nonce.Ratio := do
  let i ← c / d
  let i1 ← c % d
  let i2 ← glaze.fixed.wide_div i1 0#u128 d
  ok { c, d, whole := i, part := i2 }

/-- [glaze_joined::nonce::{glaze_joined::nonce::Ratio}::of]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.Ratio.of (self : nonce.Ratio) (x : Std.I64) : Result Std.I128 := do
  let i ← lift (IScalar.cast .I128 x)
  let i1 ← nonce.minus i
  let s ← lift (IScalar.cast .I64 i1)
  let i2 ← lift (x ^^^ s)
  let i3 ← lift (core.num.I64.wrapping_sub i2 s)
  let i4 ← lift (IScalar.hcast .U64 i3)
  let m ← lift (UScalar.cast .U128 i4)
  let i5 ← lift (core.num.U128.wrapping_mul m self.whole)
  let (i6, _) ← glaze.fixed.wide_mul m self.part
  let guess ← lift (core.num.U128.wrapping_add i5 i6)
  let i7 ← lift (core.num.U128.wrapping_mul m self.c)
  let i8 ← lift (core.num.U128.wrapping_mul guess self.d)
  let left ← lift (core.num.U128.wrapping_sub i7 i8)
  let i9 ← lift (core.num.U128.wrapping_add guess 1#u128)
  let i10 ← lift (core.num.U128.wrapping_sub left self.d)
  let i11 ← i10 >>> 127#i32
  let q ← lift (core.num.U128.wrapping_sub i9 i11)
  let i12 ← lift (UScalar.hcast .I128 q)
  let i13 ← lift (IScalar.cast .I128 s)
  let i14 ← lift (i12 ^^^ i13)
  let i15 ← lift (IScalar.cast .I128 s)
  ok (core.num.I128.wrapping_sub i14 i15)

/-- [glaze_joined::nonce::short]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.short_loop.body
  (x : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← core.num.I64.unsigned_abs i1
    let i3 ← 1#u64 <<< 23#i32
    ok (cont (iter1, all && (i2 <= i3)))

/-- [glaze_joined::nonce::short]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.short_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => nonce.short_loop.body x iter1 all1)
    (iter, all)

/-- [glaze_joined::nonce::short]:
    Source: 'glaze/joined/src/nonce.rs' -/
@[reducible]
def _root_.glaze_joined.nonce.short (x : Array Std.I64 256#usize) : Result Bool := do
  nonce.short_loop { start := 0#usize, «end» := glaze.ring.N } x true

/-- [glaze_joined::nonce::weigh]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.weigh_loop0.body
  (r : glaze.key.Rest) (i : Std.Usize) (n0 : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 256#usize) 3#usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I64
    256#usize) 3#usize) × Bool) (glaze.key.Rest × (Array (Array Std.I64
    256#usize) 3#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, sums))
  | some j =>
    let (apart1, iter2, part) ←
      if j < i
      then ok (apart, iter1, 0#usize)
      else
        do
        let b ← if apart
                then ok (j = i)
                else ok false
        let i1 ← lift (UScalar.cast_fromBool .Usize b)
        let part1 ← 2#usize - i1
        ok (apart, iter1, part1)
    let a ← Slice.index_usize n0 j
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r.x j
    let a2 ← nonce.adjoint a1
    let (a3, index_mut_back) ← Array.index_mut_usize sums part
    let a4 ← nonce.add_product a a2 a3
    let a5 := index_mut_back a4
    ok (cont (iter2, a5, apart1))

/-- [glaze_joined::nonce::weigh]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.weigh_loop0
  (iter : core.ops.range.Range Std.Usize) (r : glaze.key.Rest) (i : Std.Usize)
  (n0 : Slice (Array Std.I64 256#usize))
  (sums : Array (Array Std.I64 256#usize) 3#usize) (apart : Bool) :
  Result (glaze.key.Rest × (Array (Array Std.I64 256#usize) 3#usize))
  := do
  loop
    (fun (iter1, sums1, apart1) => nonce.weigh_loop0.body r i n0 iter1 sums1
      apart1)
    (iter, sums, apart)

/-- [glaze_joined::nonce::weigh]: loop body 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.weigh_loop1_loop0.body
  (sums : Array (Array Std.I64 256#usize) 3#usize) (p : Std.Usize)
  (ratio : nonce.Ratio) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let a ← Array.index_usize sums p
    let i2 ← Array.index_usize a i
    let i3 ← nonce.Ratio.of ratio i2
    let i4 ← lift (core.num.I128.wrapping_add i1 i3)
    let a1 ← Array.update out i i4
    ok (cont (iter1, a1))

/-- [glaze_joined::nonce::weigh]: loop 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.weigh_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I64 256#usize) 3#usize)
  (out : Array Std.I128 256#usize) (p : Std.Usize) (ratio : nonce.Ratio) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.weigh_loop1_loop0.body sums p ratio iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::weigh]: loop body 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.weigh_loop1.body
  (r : glaze.key.Rest) (sums : Array (Array Std.I64 256#usize) 3#usize)
  (v : Array (Std.I64 × Std.I64) 3#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let (_, i) ← Array.index_usize v p
    let i1 ← lift (IScalar.hcast .U128 i)
    let i2 ← i1 <<< glaze.ring.WIDE
    let (i3, _) ← Array.index_usize v p
    let i4 ← lift (IScalar.hcast .U128 i3)
    let i5 ← lift (IScalar.hcast .U128 r.scale)
    let i6 ← i4 * i5
    let ratio ← nonce.Ratio.new i2 i6
    let out1 ←
      nonce.weigh_loop1_loop0 { start := 0#usize, «end» := glaze.ring.N } sums
        out p ratio
    ok (cont (iter1, out1))

/-- [glaze_joined::nonce::weigh]: loop 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.weigh_loop1
  (iter : core.ops.range.Range Std.Usize) (r : glaze.key.Rest)
  (sums : Array (Array Std.I64 256#usize) 3#usize)
  (v : Array (Std.I64 × Std.I64) 3#usize) (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.weigh_loop1.body r sums v iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::weigh]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.weigh
  (t : glaze.key.Tested) (n0 : Slice (Array Std.I64 256#usize)) :
  Result (Array Std.I128 256#usize)
  := do
  let a := Array.repeat 256#usize 0#i64
  let sums := Array.repeat 3#usize a
  let p ← Array.index_usize t.variances 1#usize
  let apart ←
    Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqI64
      core.cmp.PartialEqI64 t.wide p
  let i := Slice.len n0
  let (r, sums1) ←
    nonce.weigh_loop0 { start := 0#usize, «end» := i } t.rest t.l n0 sums apart
  let p1 ← Array.index_usize t.variances 0#usize
  let p2 ← Array.index_usize t.variances 1#usize
  let out := Array.repeat 256#usize 0#i128
  nonce.weigh_loop1 { start := 0#usize, «end» := 3#usize } r sums1
    (Array.make 3#usize [ p1, t.wide, p2 ]) out

/-- [glaze_joined::nonce::mul_limbs]: loop body 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.mul_limbs_loop0_loop0.body
  (k : Std.Usize) (sum : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize out i
    let i2 ← Array.index_usize sum i
    let i3 ← lift (IScalar.cast .I128 i2)
    let i4 ← lift (UScalar.cast .U32 k)
    let i5 ← i4 * nonce.LIMB
    let i6 ← i3 <<< i5
    let i7 ← lift (core.num.I128.wrapping_add i1 i6)
    let a ← Array.update out i i7
    ok (cont (iter1, a))

/-- [glaze_joined::nonce::mul_limbs]: loop 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.mul_limbs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize)
  (k : Std.Usize) (sum : Array Std.I64 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.mul_limbs_loop0_loop0.body k sum iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::mul_limbs]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.mul_limbs_loop0.body
  (x : Array Std.I64 256#usize) (h : Array (Array Std.U64 512#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let sum := Array.repeat 256#usize 0#i64
    let a ← Array.index_usize h k
    let sum1 ← nonce.add_product x a sum
    let out1 ←
      nonce.mul_limbs_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N }
        out k sum1
    ok (cont (iter1, out1))

/-- [glaze_joined::nonce::mul_limbs]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.mul_limbs_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I64 256#usize)
  (h : Array (Array Std.U64 512#usize) 4#usize)
  (out : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.mul_limbs_loop0.body x h iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::mul_limbs]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.mul_limbs
  (x : Array Std.I64 256#usize) (h : Array (Array Std.U64 512#usize) 4#usize) :
  Result (Array Std.I128 256#usize)
  := do
  let out := Array.repeat 256#usize 0#i128
  nonce.mul_limbs_loop0 { start := 0#usize, «end» := 4#usize } x h out

/-- [glaze_joined::nonce::centres]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.centres_loop0.body
  (g0 : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (h : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some i =>
    let i1 ← Slice.index_usize g0 i
    let i2 ← i1 <<< nonce.DOWN
    let a ← Array.update h i i2
    ok (cont (iter1, a))

/-- [glaze_joined::nonce::centres]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.centres_loop0
  (iter : core.ops.range.Range Std.Usize) (g0 : Slice Std.I128)
  (h : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, h1) => nonce.centres_loop0.body g0 iter1 h1)
    (iter, h)

/-- [glaze_joined::nonce::centres]: loop body 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.centres_loop1.body
  (head : Array Std.I128 256#usize) (tail : Array Std.I128 256#usize)
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some i =>
    let i1 ← Array.index_usize head i
    let i2 ← Array.index_usize tail i
    let i3 ← lift (core.num.I128.wrapping_sub i1 i2)
    let i4 ← nonce.DOWN - 1#u32
    let i5 ← 1#i128 <<< i4
    let i6 ← lift (core.num.I128.wrapping_add i3 i5)
    let i7 ← i6 >>> nonce.DOWN
    let a ← Array.update h i i7
    ok (cont (iter1, a))

/-- [glaze_joined::nonce::centres]: loop 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.centres_loop1
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.I128 256#usize)
  (head : Array Std.I128 256#usize) (tail : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, h1) => nonce.centres_loop1.body head tail iter1 h1)
    (iter, h)

/-- [glaze_joined::nonce::centres]: loop body 3:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.centres_loop2_loop0.body
  (n0 : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← nonce.DOWN - 1#u32
    let i3 ← 1#i128 <<< i2
    let i4 ← lift (core.num.I128.wrapping_add i1 i3)
    let shift ← i4 >>> nonce.DOWN
    let a ← Slice.index_usize n0 j
    let i5 ← Array.index_usize a i
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← i6 <<< glaze.fixed.FRAC
    let i8 ← lift (core.num.I128.wrapping_add i7 shift)
    let a1 ← Array.update c i i8
    ok (cont (iter1, a1))

/-- [glaze_joined::nonce::centres]: loop 3:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.centres_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (n0 : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (c : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, c1) => nonce.centres_loop2_loop0.body n0 j iter1 c1)
    (iter, c)

/-- [glaze_joined::nonce::centres]: loop body 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.centres_loop2.body
  (r : glaze.key.Rest) (n0 : Slice (Array Std.I64 256#usize))
  (limbs : Array (Array Std.U64 512#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I128 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I128 256#usize))) (alloc.vec.Vec (Array Std.I128 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) r.x j
    let c ← nonce.mul_limbs a limbs
    let c1 ←
      nonce.centres_loop2_loop0 { start := 0#usize, «end» := glaze.ring.N } n0
        j c
    let out1 ← alloc.vec.Vec.push out c1
    ok (cont (iter1, out1))

/-- [glaze_joined::nonce::centres]: loop 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.centres_loop2
  (iter : core.ops.range.Range Std.Usize) (r : glaze.key.Rest)
  (n0 : Slice (Array Std.I64 256#usize))
  (limbs : Array (Array Std.U64 512#usize) 4#usize)
  (out : alloc.vec.Vec (Array Std.I128 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I128 256#usize))
  := do
  loop
    (fun (iter1, out1) => nonce.centres_loop2.body r n0 limbs iter1 out1)
    (iter, out)

/-- [glaze_joined::nonce::centres]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.centres
  (t : glaze.key.Tested) (g0 : Slice Std.I128)
  (n0 : Slice (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I128 256#usize))
  := do
  let h := Array.repeat 256#usize 0#i128
  let h1 ← nonce.centres_loop0 { start := 0#usize, «end» := glaze.ring.N } g0 h
  let head ← nonce.mul_wide t.inverse h1
  let a ← nonce.weigh t n0
  let tail ← nonce.mul_wide t.phi a
  let h2 ←
    nonce.centres_loop1 { start := 0#usize, «end» := glaze.ring.N } h1 head
      tail
  let a1 ← nonce.limb h2 0#u32
  let a2 ← nonce.limb h2 1#u32
  let a3 ← nonce.limb h2 2#u32
  let a4 ← nonce.limb h2 3#u32
  let i := Slice.len n0
  let out := alloc.vec.Vec.with_capacity (Array Std.I128 256#usize) i
  let i1 := Slice.len n0
  nonce.centres_loop2 { start := 0#usize, «end» := i1 } t.rest n0
    (Array.make 4#usize [ a1, a2, a3, a4 ]) out

/-- [glaze_joined::nonce::build]: loop body 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.build_loop0_loop0_loop0.body
  (r : nonce.Rounder)
  (centres : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (y : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))) (glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, y))
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        centres
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I128 256#usize)) v j
    let i1 ← Array.index_usize a i
    let (i2, d1) ← nonce.Rounder.round r d i1
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) y j
    let a2 ← Array.update a1 i i2
    let v1 := index_mut_back a2
    ok (cont (iter1, d1, v1))

/-- [glaze_joined::nonce::build]: loop 2:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.build_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (r : nonce.Rounder)
  (centres : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  (y : alloc.vec.Vec (Array Std.I64 256#usize)) (j : Std.Usize) :
  Result (glaze.draw.Draw × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, d1, y1) => nonce.build_loop0_loop0_loop0.body r centres j
      iter1 d1 y1)
    (iter, d, y)

/-- [glaze_joined::nonce::build]: loop body 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.build_loop0_loop0.body
  (r : nonce.Rounder)
  (centres : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (y : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))) (glaze.draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, y))
  | some j =>
    let (d1, y1) ←
      nonce.build_loop0_loop0_loop0 { start := 0#usize, «end» := glaze.ring.N }
        d r centres y j
    ok (cont (iter1, d1, y1))

/-- [glaze_joined::nonce::build]: loop 1:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.build_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (r : nonce.Rounder)
  (centres : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  (y : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (glaze.draw.Draw × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, d1, y1) => nonce.build_loop0_loop0.body r centres iter1 d1 y1)
    (iter, d, y)

/-- [glaze_joined::nonce::build]: loop body 4:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.build_loop0_loop1_loop0.body
  (cell : Std.I64) (w : alloc.vec.Vec (Array Std.U32 256#usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (top : Bool)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (Array Std.U16 256#usize))) (Bool × (alloc.vec.Vec (Array Std.U16
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, cells))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) w j
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← glaze.params.Q - 1#i64
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) w j
    let i4 ← Array.index_usize a1 i
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (IScalar.hcast .U64 cell)
    let i7 ← glaze_proof.field.quotient i5 i6
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U16 256#usize)) cells j
    let i8 ← lift (UScalar.cast .U16 i7)
    let a3 ← Array.update a2 i i8
    let v := index_mut_back a3
    ok (cont (iter1, top || (i2 = i3), v))

/-- [glaze_joined::nonce::build]: loop 4:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.build_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (cell : Std.I64)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) (top : Bool)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) (j : Std.Usize) :
  Result (Bool × (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, top1, cells1) => nonce.build_loop0_loop1_loop0.body cell w j
      iter1 top1 cells1)
    (iter, top, cells)

/-- [glaze_joined::nonce::build]: loop body 3:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.build_loop0_loop1.body
  (cell : Std.I64) (w : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (top : Bool)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (Array Std.U16 256#usize))) (Bool × (alloc.vec.Vec (Array Std.U16
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, cells))
  | some j =>
    let (top1, cells1) ←
      nonce.build_loop0_loop1_loop0 { start := 0#usize, «end» := glaze.ring.N }
        cell w top cells j
    ok (cont (iter1, top1, cells1))

/-- [glaze_joined::nonce::build]: loop 3:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.build_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (cell : Std.I64)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) (top : Bool)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (Bool × (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, top1, cells1) => nonce.build_loop0_loop1.body cell w iter1
      top1 cells1)
    (iter, top, cells)

/-- [glaze_joined::nonce::build]: loop body 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.nonce.build_loop0.body
  (s : glaze.nonce.Samplers) (r : nonce.Rounder) (p : glaze.fips.Public)
  (cell : Std.I64) (t : glaze.key.Tested) (g0 : Slice Std.I128)
  (d : glaze.draw.Draw) :
  Result (ControlFlow glaze.draw.Draw ((alloc.vec.Vec (Array Std.I64
    256#usize)) × (alloc.vec.Vec (Array Std.U16 256#usize)) × glaze.draw.Draw))
  := do
  let (v, d1) ← glaze.nonce.Samplers.draw s d
  let n0 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) n0
  let s1 := alloc.vec.Vec.deref v1
  let v2 ← nonce.centres t g0 s1
  let centres ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes))) v2
  let a := Array.repeat 256#usize 0#i64
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))) centres
  let i := alloc.vec.Vec.len v3
  let y ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let i1 := alloc.vec.Vec.len y
  let (d2, y1) ←
    nonce.build_loop0_loop0 { start := 0#usize, «end» := i1 } d1 r centres y
  let s2 := alloc.vec.Vec.deref y1
  let w ← glaze.fips.Public.image p s2
  let a1 := Array.repeat 256#usize 0#u16
  let i2 := alloc.vec.Vec.len w
  let cells ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16)
      a1 i2
  let i3 := alloc.vec.Vec.len w
  let (top, cells1) ←
    nonce.build_loop0_loop1 { start := 0#usize, «end» := i3 } cell w false
      cells
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w
  let b ← ct.open core.core.marker.CopyBool top
  if b
  then ok (cont d2)
  else ok (done (y1, cells1, d2))

/-- [glaze_joined::nonce::build]: loop 0:
    Source: 'glaze/joined/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_joined.nonce.build_loop0
  (d : glaze.draw.Draw) (s : glaze.nonce.Samplers) (r : nonce.Rounder)
  (p : glaze.fips.Public) (cell : Std.I64) (t : glaze.key.Tested)
  (g0 : Slice Std.I128) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.U16 256#usize)) × glaze.draw.Draw)
  := do
  loop
    (fun d1 => nonce.build_loop0.body s r p cell t g0 d1)
    d

/-- [glaze_joined::nonce::build]:
    Source: 'glaze/joined/src/nonce.rs' -/
def _root_.glaze_joined.nonce.build
  (d : glaze.draw.Draw) (s : glaze.nonce.Samplers) (r : nonce.Rounder)
  (p : glaze.fips.Public) (cell : Std.I64) (t : glaze.key.Tested)
  (g0 : Slice Std.I128) :
  Result (glaze.nonce.Nonce × glaze.draw.Draw)
  := do
  let (v, v1, d1) ← nonce.build_loop0 d s r p cell t g0
  ok ({ y := v, cells := v1 }, d1)

end glaze_joined
