-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::fixed::mask]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.mask (bit : Bool) : Result Std.U128 := do
  let i ← lift (UScalar.cast_fromBool .U64 bit)
  let i1 ← core.hint.black_box i
  let i2 ← lift (UScalar.cast .U128 i1)
  ok (core.num.U128.wrapping_sub 0#u128 i2)

/-- [glaze::fixed::wide_div]: loop body 0:
    Source: 'glaze/core/src/fixed.rs' -/
@[rust_loop_body]
def _root_.glaze.fixed.wide_div_loop.body
  (lo : Std.U128) (d : Std.U128)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (r : Std.U128) (q : Std.U128) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.I32)) × Std.U128 × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      iter
  match o with
  | none => ok (done q)
  | some i =>
    let i1 ← r >>> 127#i32
    let i2 ← r <<< 1#i32
    let i3 ← lo >>> i
    let i4 ← lift (i3 &&& 1#u128)
    let r1 ← lift (i2 ||| i4)
    let (_, b) ← lift (core.num.U128.overflowing_sub r1 d)
    let take ← fixed.mask ((i1 = 1#u128) || (¬ b))
    let i5 ← lift (d &&& take)
    let r2 ← lift (core.num.U128.wrapping_sub r1 i5)
    let i6 ← q <<< 1#i32
    let i7 ← lift (take &&& 1#u128)
    let q1 ← lift (i6 ||| i7)
    ok (cont (iter1, r2, q1))

/-- [glaze::fixed::wide_div]: loop 0:
    Source: 'glaze/core/src/fixed.rs' -/
@[rust_loop]
def _root_.glaze.fixed.wide_div_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (lo : Std.U128) (d : Std.U128) (r : Std.U128) (q : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, r1, q1) => fixed.wide_div_loop.body lo d iter1 r1 q1)
    (iter, r, q)

/-- [glaze::fixed::wide_div]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.wide_div
  (hi : Std.U128) (lo : Std.U128) (d : Std.U128) : Result Std.U128 := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      { start := 0#i32, «end» := 128#i32 }
  fixed.wide_div_loop iter lo d hi 0#u128

/-- [glaze::fixed::join]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.join (m : Std.U128) (s : Std.U128) : Result Std.I128 := do
  let i ← lift (m ^^^ s)
  let i1 ← lift (core.num.U128.wrapping_sub i s)
  ok (UScalar.hcast .I128 i1)

/-- [glaze::fixed::split]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.split (x : Std.I128) : Result (Std.U128 × Std.U128) := do
  let s ← fixed.mask (x < 0#i128)
  let i ← lift (IScalar.hcast .U128 x)
  let i1 ← lift (i ^^^ s)
  let i2 ← lift (core.num.U128.wrapping_sub i1 s)
  ok (i2, s)

/-- [glaze::fixed::wide_mul]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.wide_mul
  (a : Std.U128) (b : Std.U128) : Result (Std.U128 × Std.U128) := do
  let i ← lift (UScalar.cast .U64 a)
  let a0 ← lift (UScalar.cast .U128 i)
  let a1 ← a >>> 64#i32
  let i1 ← lift (UScalar.cast .U64 b)
  let b0 ← lift (UScalar.cast .U128 i1)
  let b1 ← b >>> 64#i32
  let p00 ← a0 * b0
  let p01 ← a0 * b1
  let p10 ← a1 * b0
  let p11 ← a1 * b1
  let i2 ← p00 >>> 64#i32
  let i3 ← lift (UScalar.cast .U64 p01)
  let i4 ← lift (UScalar.cast .U128 i3)
  let i5 ← i2 + i4
  let i6 ← lift (UScalar.cast .U64 p10)
  let i7 ← lift (UScalar.cast .U128 i6)
  let mid ← i5 + i7
  let i8 ← lift (UScalar.cast .U64 p00)
  let i9 ← lift (UScalar.cast .U128 i8)
  let i10 ← mid <<< 64#i32
  let low ← lift (i9 ||| i10)
  let i11 ← p01 >>> 64#i32
  let i12 ← p11 + i11
  let i13 ← p10 >>> 64#i32
  let i14 ← i12 + i13
  let i15 ← mid >>> 64#i32
  let high ← i14 + i15
  ok (high, low)

/-- [glaze::fixed::mul_div]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.mul_div
  (a : Std.I128) (c : Std.I128) (d : Std.I128) : Result Std.I128 := do
  let (ma, na) ← fixed.split a
  let (mc, nc) ← fixed.split c
  let (md, nd) ← fixed.split d
  let (hi, lo) ← fixed.wide_mul ma mc
  let i ← fixed.wide_div hi lo md
  let i1 ← lift (na ^^^ nc)
  let i2 ← lift (i1 ^^^ nd)
  fixed.join i i2

/-- [glaze::fixed::LN2]
    Source: 'glaze/core/src/fixed.rs' -/
@[global_simps, irreducible]
def _root_.glaze.fixed.LN2 : Std.I128 := 12786308645202655660#i128

/-- [glaze::fixed::div]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.div (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let (ma, na) ← fixed.split a
  let (mb, nb) ← fixed.split b
  let i ← ma >>> 64#i32
  let i1 ← ma <<< 64#i32
  let i2 ← fixed.wide_div i i1 mb
  let i3 ← lift (na ^^^ nb)
  fixed.join i2 i3

/-- [glaze::fixed::mul]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.mul (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let (ma, na) ← fixed.split a
  let (mb, nb) ← fixed.split b
  let (hi, lo) ← fixed.wide_mul ma mb
  let i ← 1#u128 <<< 63#i32
  let (lo1, carry) ← lift (core.num.U128.overflowing_add lo i)
  let i1 ← lift (UScalar.cast_fromBool .U128 carry)
  let hi1 ← hi + i1
  let i2 ← hi1 <<< 64#i32
  let i3 ← lo1 >>> 64#i32
  let i4 ← lift (i2 ||| i3)
  let i5 ← lift (na ^^^ nb)
  fixed.join i4 i5

/-- [glaze::fixed::FRAC]
    Source: 'glaze/core/src/fixed.rs' -/
@[global_simps, irreducible] def _root_.glaze.fixed.FRAC : Std.U32 := 64#u32

/-- [glaze::fixed::ONE]
    Source: 'glaze/core/src/fixed.rs' -/
@[global_simps, irreducible]
def _root_.glaze.fixed.ONE : Result Std.I128 := 1#i128 <<< fixed.FRAC

/-- [glaze::fixed::times]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.times (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  ok (core.num.I128.wrapping_mul a b)

/-- [glaze::fixed::isqrt_wide]: loop body 0:
    Source: 'glaze/core/src/fixed.rs' -/
@[rust_loop_body]
def _root_.glaze.fixed.isqrt_wide_loop.body
  (hi : Std.U128) (lo : Std.U128)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (r : Std.U128) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.I32)) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      iter
  match o with
  | none => ok (done r)
  | some i =>
    let i1 ← 1#u128 <<< i
    let t ← lift (r ||| i1)
    let (th, tl) ← fixed.wide_mul t t
    let (_, low) ← lift (core.num.U128.overflowing_sub lo tl)
    let (left, high) ← lift (core.num.U128.overflowing_sub hi th)
    let i2 ← lift (UScalar.cast_fromBool .U128 low)
    let (_, b) ← lift (core.num.U128.overflowing_sub left i2)
    let i3 ← 1#u128 <<< i
    let i4 ← fixed.mask (¬ (high || b))
    let i5 ← lift (i3 &&& i4)
    let r1 ← lift (r ||| i5)
    ok (cont (iter1, r1))

/-- [glaze::fixed::isqrt_wide]: loop 0:
    Source: 'glaze/core/src/fixed.rs' -/
@[rust_loop]
def _root_.glaze.fixed.isqrt_wide_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.I32))
  (hi : Std.U128) (lo : Std.U128) (r : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, r1) => fixed.isqrt_wide_loop.body hi lo iter1 r1)
    (iter, r)

/-- [glaze::fixed::isqrt_wide]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.isqrt_wide (hi : Std.U128) (lo : Std.U128) : Result Std.U128 := do
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32)
      { start := 0#i32, «end» := 128#i32 }
  fixed.isqrt_wide_loop iter hi lo 0#u128

/-- [glaze::fixed::isqrt]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.isqrt (x : Std.U128) : Result Std.U128 := do
  fixed.isqrt_wide 0#u128 x

/-- [glaze::fixed::larger]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.larger (a : Std.I128) (b : Std.I128) : Result Std.I128 := do
  let i ← fixed.mask (a < b)
  let m ← lift (UScalar.hcast .I128 i)
  let i1 ← lift (~~~ m)
  let i2 ← lift (a &&& i1)
  let i3 ← lift (b &&& m)
  ok (i2 ||| i3)

/-- [glaze::fixed::sqrt]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.sqrt (x : Std.I128) : Result Std.I128 := do
  let m ← lift (IScalar.hcast .U128 x)
  let i ← m >>> 64#i32
  let i1 ← m <<< 64#i32
  let i2 ← fixed.isqrt_wide i i1
  ok (UScalar.hcast .I128 i2)

/-- [glaze::fixed::mul_shift]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.mul_shift
  (a : Std.I128) (b : Std.I128) (s : Std.U32) : Result Std.I128 := do
  let (ma, na) ← fixed.split a
  let (mb, nb) ← fixed.split b
  let (hi, lo) ← fixed.wide_mul ma mb
  let i ← s - 1#u32
  let i1 ← 1#u128 <<< i
  let (lo1, carry) ← lift (core.num.U128.overflowing_add lo i1)
  let i2 ← lift (UScalar.cast_fromBool .U128 carry)
  let hi1 ← hi + i2
  let i3 ← 128#u32 - s
  let i4 ← hi1 <<< i3
  let i5 ← lo1 >>> s
  let i6 ← lift (i4 ||| i5)
  let i7 ← lift (na ^^^ nb)
  fixed.join i6 i7

/-- [glaze::fixed::norm]: loop body 0:
    Source: 'glaze/core/src/fixed.rs' -/
@[rust_loop_body]
def _root_.glaze.fixed.norm_loop.body
  (v : Slice Std.I128) (iter : core.ops.range.Range Std.Usize) (hi : Std.U128)
  (lo : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × Std.U128)
    (Std.U128 × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (hi, lo))
  | some i =>
    let i1 ← Slice.index_usize v i
    let (m, _) ← fixed.split i1
    let (h, l) ← fixed.wide_mul m m
    let (sum, carry) ← lift (core.num.U128.overflowing_add lo l)
    let i2 ← lift (UScalar.cast_fromBool .U128 carry)
    let i3 ← h + i2
    let hi1 ← hi + i3
    ok (cont (iter1, hi1, sum))

/-- [glaze::fixed::norm]: loop 0:
    Source: 'glaze/core/src/fixed.rs' -/
@[rust_loop]
def _root_.glaze.fixed.norm_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.I128) (hi : Std.U128)
  (lo : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  loop
    (fun (iter1, hi1, lo1) => fixed.norm_loop.body v iter1 hi1 lo1)
    (iter, hi, lo)

/-- [glaze::fixed::norm]:
    Source: 'glaze/core/src/fixed.rs' -/
def _root_.glaze.fixed.norm (v : Slice Std.I128) : Result Std.U128 := do
  let i := Slice.len v
  let (hi, lo) ←
    fixed.norm_loop { start := 0#usize, «end» := i } v 0#u128 0#u128
  let i1 ← hi <<< 64#i32
  let i2 ← lo >>> 64#i32
  let i3 ← lift (i1 ||| i2)
  let i4 ← lo <<< 64#i32
  fixed.isqrt_wide i3 i4

end glaze
