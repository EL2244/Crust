-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::capped::fixed::ONE]
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.capped.fixed.ONE : Result Std.U128 := 1#u128 <<< 127#i32

/-- [rime_earned::capped::fixed::inverses]: loop body 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.fixed.inverses_loop.body
  (out : Array Std.U128 16#usize) (k : Std.Usize) (factorial : Std.U128) :
  Result (ControlFlow ((Array Std.U128 16#usize) × Std.Usize × Std.U128) (Array
    Std.U128 16#usize))
  := do
  if k < 16#usize
  then
    let i ← lift (UScalar.cast .U128 k)
    let factorial1 ← factorial * i
    let i1 ← capped.fixed.ONE
    let i2 ← i1 / factorial1
    let a ← Array.update out k i2
    let k1 ← k + 1#usize
    ok (cont (a, k1, factorial1))
  else ok (done out)

/-- [rime_earned::capped::fixed::inverses]: loop 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.fixed.inverses_loop
  (out : Array Std.U128 16#usize) (k : Std.Usize) (factorial : Std.U128) :
  Result (Array Std.U128 16#usize)
  := do
  loop
    (fun (out1, k1, factorial1) => capped.fixed.inverses_loop.body out1 k1
      factorial1)
    (out, k, factorial)

/-- [rime_earned::capped::fixed::inverses]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.inverses : Result (Array Std.U128 16#usize) := do
  let i ← capped.fixed.ONE
  let out := Array.repeat 16#usize i
  capped.fixed.inverses_loop out 1#usize 1#u128

/-- [rime_earned::capped::fixed::INVERSE]
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.capped.fixed.INVERSE : Result (Array Std.U128 16#usize) :=
  capped.fixed.inverses

/-- [rime_earned::capped::fixed::mul]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.mul (a : Std.U128) (b : Std.U128) : Result Std.U128 := do
  let a1 ← a >>> 64#i32
  let a0 ← lift (a &&& 18446744073709551615#u128)
  let b1 ← b >>> 64#i32
  let b0 ← lift (b &&& 18446744073709551615#u128)
  let i ← lift (core.num.U128.wrapping_mul a1 b1)
  let i1 ← i <<< 1#i32
  let i2 ← lift (core.num.U128.wrapping_mul a1 b0)
  let i3 ← i2 >>> 63#i32
  let i4 ← lift (core.num.U128.wrapping_add i1 i3)
  let i5 ← lift (core.num.U128.wrapping_mul a0 b1)
  let i6 ← i5 >>> 63#i32
  ok (core.num.U128.wrapping_add i4 i6)

/-- [rime_earned::capped::fixed::mask]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.mask (bit : Std.U64) : Result Std.U128 := do
  let i ← core.num.U64.wrapping_neg bit
  let word ← core.hint.black_box i
  let i1 ← lift (core.convert.num.FromU128U64.from word)
  let i2 ← i1 <<< 64#i32
  let i3 ← lift (core.convert.num.FromU128U64.from word)
  ok (i2 ||| i3)

/-- [rime_earned::capped::fixed::choose]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.choose
  (mask : Std.U128) (a : Std.U128) (b : Std.U128) : Result Std.U128 := do
  let word ← lift (UScalar.cast .U64 mask)
  let differ ← lift (a ^^^ b)
  let i ← b >>> 64#i32
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← differ >>> 64#i32
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← lift (word &&& i3)
  let high ← lift (i1 ^^^ i4)
  let i5 ← lift (core.convert.num.FromU128U64.from high)
  let i6 ← i5 <<< 64#i32
  let i7 ← lift (UScalar.cast .U64 b)
  let i8 ← lift (UScalar.cast .U64 differ)
  let i9 ← lift (word &&& i8)
  let i10 ← lift (i7 ^^^ i9)
  let i11 ← lift (core.convert.num.FromU128U64.from i10)
  ok (i6 ||| i11)

/-- [rime_earned::capped::fixed::series]: loop body 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.fixed.series_loop.body
  (n : Std.Usize) (square : Std.U128) (iter : core.ops.range.Range Std.Usize)
  (even : Std.U128) (odd : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128 × Std.U128)
    (Std.U128 × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (even, odd))
  | some step =>
    let i ← n - 1#usize
    let k ← i - step
    let a ← capped.fixed.INVERSE
    let i1 ← 2#usize * k
    let i2 ← Array.index_usize a i1
    let i3 ← capped.fixed.mul even square
    let even1 ← lift (core.num.U128.wrapping_add i2 i3)
    let a1 ← capped.fixed.INVERSE
    let i4 ← 2#usize * k
    let i5 ← i4 + 1#usize
    let i6 ← Array.index_usize a1 i5
    let i7 ← capped.fixed.mul odd square
    let odd1 ← lift (core.num.U128.wrapping_add i6 i7)
    ok (cont (iter1, even1, odd1))

/-- [rime_earned::capped::fixed::series]: loop 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.fixed.series_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (square : Std.U128)
  (even : Std.U128) (odd : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  loop
    (fun (iter1, even1, odd1) => capped.fixed.series_loop.body n square iter1
      even1 odd1)
    (iter, even, odd)

/-- [rime_earned::capped::fixed::series]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.series
  (x : Std.U128) (n : Std.Usize) : Result (Std.U128 × Std.U128) := do
  let square ← capped.fixed.mul x x
  let a ← capped.fixed.INVERSE
  let i ← 2#usize * n
  let even ← Array.index_usize a i
  let a1 ← capped.fixed.INVERSE
  let i1 ← 2#usize * n
  let i2 ← i1 + 1#usize
  let odd ← Array.index_usize a1 i2
  let (even1, odd1) ←
    capped.fixed.series_loop { start := 0#usize, «end» := n } n square even odd
  let i3 ← capped.fixed.mul odd1 x
  ok (even1, i3)

/-- [rime_earned::capped::fixed::exp_both]: loop body 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.fixed.exp_both_loop.body
  (iter : core.ops.range.Range Std.U32) (up : Std.U128) (down : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U128 × Std.U128)
    (Std.U128 × Std.U128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (up, down))
  | some _ =>
    let up1 ← capped.fixed.mul up up
    let down1 ← capped.fixed.mul down down
    ok (cont (iter1, up1, down1))

/-- [rime_earned::capped::fixed::exp_both]: loop 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.fixed.exp_both_loop
  (iter : core.ops.range.Range Std.U32) (up : Std.U128) (down : Std.U128) :
  Result (Std.U128 × Std.U128)
  := do
  loop
    (fun (iter1, up1, down1) => capped.fixed.exp_both_loop.body iter1 up1
      down1)
    (iter, up, down)

/-- [rime_earned::capped::fixed::exp_both]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.exp_both
  (x : Std.U128) (s : Std.U32) (n : Std.Usize) :
  Result (Std.U128 × Std.U128)
  := do
  let (even, odd) ← capped.fixed.series x n
  let up ← lift (core.num.U128.wrapping_add even odd)
  let down ← lift (core.num.U128.wrapping_sub even odd)
  capped.fixed.exp_both_loop { start := 0#u32, «end» := s } up down

/-- [rime_earned::capped::fixed::exp_down]: loop body 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.fixed.exp_down_loop.body
  (iter : core.ops.range.Range Std.U32) (down : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done down)
  | some _ => let down1 ← capped.fixed.mul down down
              ok (cont (iter1, down1))

/-- [rime_earned::capped::fixed::exp_down]: loop 0:
    Source: 'rime-earned/src/capped/fixed.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.fixed.exp_down_loop
  (iter : core.ops.range.Range Std.U32) (down : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, down1) => capped.fixed.exp_down_loop.body iter1 down1)
    (iter, down)

/-- [rime_earned::capped::fixed::exp_down]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.exp_down
  (x : Std.U128) (s : Std.U32) (n : Std.Usize) : Result Std.U128 := do
  let (even, odd) ← capped.fixed.series x n
  let down ← lift (core.num.U128.wrapping_sub even odd)
  capped.fixed.exp_down_loop { start := 0#u32, «end» := s } down

/-- [rime_earned::capped::fixed::coin]:
    Source: 'rime-earned/src/capped/fixed.rs' -/
def _root_.rime_earned.capped.fixed.coin
  (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U128 := do
  let word := Array.repeat 16#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) word
      { «end» := 12#usize }
  let i ← «at» + 12#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let word1 := index_mut_back s2
  ok (core.num.U128.from_le_bytes word1)

end rime_earned
