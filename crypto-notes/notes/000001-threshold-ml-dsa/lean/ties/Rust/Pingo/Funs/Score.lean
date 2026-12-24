-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::score::BITS]
    Source: 'glaze/shared/src/score.rs' -/
@[global_simps, irreducible] def _root_.pingo.score.BITS : Std.U32 := 80#u32

/-- [pingo::score::UP]
    Source: 'glaze/shared/src/score.rs' -/
@[global_simps, irreducible]
def _root_.pingo.score.UP : Array Std.U128 9#usize :=
  Array.make 9#usize [
    0#u128, 1207289910674101925331493#u128, 1634432808012152287431#u128,
    1475133454021221026#u128, 998520111918420#u128, 540719843991#u128,
    244009398#u128, 94383#u128, 31#u128
    ]

/-- [pingo::score::DITHER]
    Source: 'glaze/shared/src/score.rs' -/
@[global_simps, irreducible]
def _root_.pingo.score.DITHER : Std.I128 := 260138115340208#i128

/-- [pingo::score::plain]: loop body 0:
    Source: 'glaze/shared/src/score.rs' -/
@[rust_loop_body]
def _root_.pingo.score.plain_loop.body
  (kc : Array Std.I64 256#usize) (g : Slice Std.I128)
  (iter : core.ops.range.Range Std.Usize) (dot : Std.I128) (n2 : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128 × Std.I128)
    (Std.I128 × Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dot, n2))
  | some i =>
    let i1 ← Array.index_usize kc i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← Slice.index_usize g i
    let i4 ← lift (core.num.I128.wrapping_mul i2 i3)
    let dot1 ← lift (core.num.I128.wrapping_add dot i4)
    let i5 ← Array.index_usize kc i
    let i6 ← lift (IScalar.cast .I128 i5)
    let i7 ← Array.index_usize kc i
    let i8 ← lift (IScalar.cast .I128 i7)
    let i9 ← i6 * i8
    let n21 ← n2 + i9
    ok (cont (iter1, dot1, n21))

/-- [pingo::score::plain]: loop 0:
    Source: 'glaze/shared/src/score.rs' -/
@[rust_loop]
def _root_.pingo.score.plain_loop
  (iter : core.ops.range.Range Std.Usize) (kc : Array Std.I64 256#usize)
  (g : Slice Std.I128) (dot : Std.I128) (n2 : Std.I128) :
  Result (Std.I128 × Std.I128)
  := do
  loop
    (fun (iter1, dot1, n21) => score.plain_loop.body kc g iter1 dot1 n21)
    (iter, dot, n2)

/-- [pingo::score::plain]:
    Source: 'glaze/shared/src/score.rs' -/
def _root_.pingo.score.plain
  (b : Std.I64) (kc : Array Std.I64 256#usize) (g : Slice Std.I128) :
  Result Std.I128
  := do
  let (dot, n2) ←
    score.plain_loop { start := 0#usize, «end» := 256#usize } kc g 0#i128
      0#i128
  let i ← lift (IScalar.cast .I128 b)
  let i1 ← lift (IScalar.cast .I128 b)
  let b2 ← i * i1
  let i2 ← b2 - n2
  let i3 ← lift (IScalar.hcast .U128 i2)
  let root ← glaze.fixed.isqrt_wide i3 0#u128
  let i4 ← params.DIM - 1#usize
  let last ← Slice.index_usize g i4
  let i5 ← lift (IScalar.hcast .U128 last)
  let (hi, lo) ← glaze.fixed.wide_mul root i5
  let i6 ← last >>> 127#i32
  let i7 ← lift (IScalar.hcast .U64 i6)
  let i8 ← core.hint.black_box i7
  let i9 ← lift (UScalar.hcast .I64 i8)
  let i10 ← lift (IScalar.cast .I128 i9)
  let minus ← lift (IScalar.hcast .U128 i10)
  let i11 ← lift (IScalar.hcast .U128 dot)
  let i12 ← i11 <<< 64#i32
  let (lo1, carry) ← lift (core.num.U128.overflowing_add lo i12)
  let i13 ← lift (root &&& minus)
  let i14 ← lift (core.num.U128.wrapping_sub hi i13)
  let i15 ← dot >>> 64#i32
  let i16 ← lift (IScalar.hcast .U128 i15)
  let i17 ← lift (core.num.U128.wrapping_add i14 i16)
  let i18 ← lift (UScalar.cast_fromBool .U128 carry)
  let hi1 ← lift (core.num.U128.wrapping_add i17 i18)
  let i19 ← hi1 <<< 50#i32
  let i20 ← lo1 >>> 78#i32
  let i21 ← lift (i19 ||| i20)
  let sum ← lift (UScalar.hcast .I128 i21)
  let i22 ← -. sum
  let i23 ← glaze.fixed.mul_shift b2 params.LN2_WIDE 83#u32
  i22 - i23

/-- [pingo::score::up]: loop body 0:
    Source: 'glaze/shared/src/score.rs' -/
@[rust_loop_body]
def _root_.pingo.score.up_loop.body
  (x : Std.U128)
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (e : Std.U128) :
  Result (ControlFlow ((core.iter.adapters.rev.Rev (core.ops.range.Range
    Std.Usize)) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) iter
  match o with
  | none => ok (done e)
  | some k =>
    let (hi, lo) ← glaze.fixed.wide_mul e x
    let i ← Array.index_usize score.UP k
    let i1 ← 128#u32 - score.BITS
    let i2 ← hi <<< i1
    let i3 ← lo >>> score.BITS
    let i4 ← lift (i2 ||| i3)
    let e1 ← i + i4
    ok (cont (iter1, e1))

/-- [pingo::score::up]: loop 0:
    Source: 'glaze/shared/src/score.rs' -/
@[rust_loop]
def _root_.pingo.score.up_loop
  (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
  (x : Std.U128) (e : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, e1) => score.up_loop.body x iter1 e1)
    (iter, e)

/-- [pingo::score::up]:
    Source: 'glaze/shared/src/score.rs' -/
def _root_.pingo.score.up (x : Std.U128) : Result Std.U128 := do
  let s ← lift (Array.to_slice score.UP)
  let i := Slice.len s
  let iter ←
    core.iter.traits.iterator.Iterator.rev.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      (core.ops.range.Range.Insts.DoubleEndedIterator
      core.iter.range.StepUsize) { start := 0#usize, «end» := i }
  score.up_loop iter x 0#u128

/-- [pingo::score::round_at]:
    Source: 'glaze/shared/src/score.rs' -/
def _root_.pingo.score.round_at
  (x : Std.I128) (u1 : Std.U128) (u2 : Std.U128) (u : Std.U128) :
  Result Std.I64
  := do
  let i ← u1 + u2
  let i1 ← lift (UScalar.hcast .I128 i)
  let i2 ← x + i1
  let i3 ← 1#i128 <<< 70#i32
  let i4 ← i2 - i3
  let y ← i4 - score.DITHER
  let i5 ← lift (IScalar.hcast .U128 y)
  let i6 ← 1#u128 <<< score.BITS
  let i7 ← i6 - 1#u128
  let i8 ← lift (i5 &&& i7)
  let chance ← score.up i8
  let i9 ← y >>> score.BITS
  let i10 ← lift (IScalar.cast .I64 i9)
  let i11 ← lift (core.num.U128.wrapping_sub u chance)
  let i12 ← i11 >>> 127#i32
  let i13 ← lift (UScalar.hcast .I64 i12)
  i10 + i13

/-- [pingo::score::corner]:
    Source: 'glaze/shared/src/score.rs' -/
def _root_.pingo.score.corner
  (u1 : Std.U128) (u2 : Std.U128) (u : Std.U128) : Result Bool := do
  let i ← u1 >>> 44#i32
  let a ← lift (UScalar.cast .U64 i)
  let i1 ← u2 >>> 44#i32
  let b ← lift (UScalar.cast .U64 i1)
  let i2 ← u >>> 44#i32
  let c ← lift (UScalar.cast .U64 i2)
  let i3 ← 1#u64 <<< 26#i32
  let top ← i3 - 1#u64
  let i4 ← lift (a ^^^ top)
  let i5 ← lift (b ^^^ top)
  let i6 ← lift (i4 ||| i5)
  let i7 ← lift (i6 ||| c)
  let i8 ← lift (a ||| b)
  let i9 ← 1#u64 <<< 36#i32
  let i10 ← i9 - 1#u64
  let i11 ← lift (c ^^^ i10)
  let i12 ← lift (i8 ||| i11)
  ok ((i7 = 0#u64) || (i12 = 0#u64))

/-- [pingo::score::word]:
    Source: 'glaze/shared/src/score.rs' -/
def _root_.pingo.score.word
  (r : glaze.draw.Draw) (bits : Std.U32) :
  Result (Std.U128 × glaze.draw.Draw)
  := do
  let b := Array.repeat 16#usize 0#u8
  let i ← core.num.U32.div_ceil bits 8#u32
  let i1 ← lift (UScalar.cast .Usize i)
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) b { «end» := i1 }
  let (r1, s1) ← glaze.draw.Draw.fill r s
  let b1 := index_mut_back s1
  let i2 ← lift (core.num.U128.from_le_bytes b1)
  let i3 ← 1#u128 <<< bits
  let i4 ← i3 - 1#u128
  let i5 ← lift (i2 &&& i4)
  ok (i5, r1)

/-- [pingo::score::rounded]: loop body 0:
    Source: 'glaze/shared/src/score.rs' -/
@[rust_loop_body]
def _root_.pingo.score.rounded_loop.body
  (r : glaze.draw.Draw) :
  Result (ControlFlow glaze.draw.Draw (glaze.draw.Draw × Std.U128 × Std.U128 ×
    Std.U128))
  := do
  let (u1, r1) ← score.word r 70#u32
  let (u2, r2) ← score.word r1 70#u32
  let (u, r3) ← score.word r2 score.BITS
  let b ← score.corner u1 u2 u
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then ok (cont r3)
  else ok (done (r3, u1, u2, u))

/-- [pingo::score::rounded]: loop 0:
    Source: 'glaze/shared/src/score.rs' -/
@[rust_loop]
def _root_.pingo.score.rounded_loop
  (r : glaze.draw.Draw) :
  Result (glaze.draw.Draw × Std.U128 × Std.U128 × Std.U128)
  := do
  loop
    (fun r1 => score.rounded_loop.body r1)
    r

/-- [pingo::score::rounded]:
    Source: 'glaze/shared/src/score.rs' -/
def _root_.pingo.score.rounded
  (r : glaze.draw.Draw) (d : params.Derived) (kappa : Array Std.I64 256#usize)
  (c : Array Std.I64 256#usize) (l : glaze.latent.Latent) :
  Result ((Option Std.I64) × glaze.draw.Draw)
  := do
  let o ← glaze.score.pad kappa c d.b
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (kc, _) := val
    let s := alloc.vec.Vec.deref l.g
    let x ← score.plain d.b kc s
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes) kc
    let (r1, u1, u2, u) ← score.rounded_loop r
    let i ← score.round_at x u1 u2 u
    ok (some i, r1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        Std.I64 residual
    ok (o1, r)

end pingo
