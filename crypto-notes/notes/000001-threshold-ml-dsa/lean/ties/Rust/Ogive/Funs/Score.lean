-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Link
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::score::pad_value]: loop body 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop_body]
def _root_.ogive.score.pad_value_loop.body
  (x : Array Std.I32 256#usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some r =>
    let i ← «at» + r
    let i1 ← Array.index_usize x i
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let i3 ← 14#usize * r
    let i4 ← i2 <<< i3
    let sum1 ← lift (core.num.I64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [ogive::score::pad_value]: loop 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop]
def _root_.ogive.score.pad_value_loop
  (iter : core.ops.range.Range Std.Usize) (x : Array Std.I32 256#usize)
  («at» : Std.Usize) (sum : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, sum1) => score.pad_value_loop.body x «at» iter1 sum1)
    (iter, sum)

/-- [ogive::score::pad_value]:
    Source: 'ogive/src/score.rs' -/
@[reducible]
def _root_.ogive.score.pad_value
  (x : Array Std.I32 256#usize) («at» : Std.Usize) : Result Std.I64 := do
  score.pad_value_loop { start := 0#usize, «end» := 4#usize } x «at» 0#i64

/-- [ogive::score::word]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.word (b : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let i ← Slice.index_usize b «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize b i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize b i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize b i5
  let i7 ← «at» + 4#usize
  let i8 ← Slice.index_usize b i7
  let i9 ← «at» + 5#usize
  let i10 ← Slice.index_usize b i9
  let i11 ← «at» + 6#usize
  let i12 ← Slice.index_usize b i11
  let i13 ← «at» + 7#usize
  let i14 ← Slice.index_usize b i13
  ok (core.num.U64.from_le_bytes
    (Array.make 8#usize [ i, i2, i4, i6, i8, i10, i12, i14 ]))

/-- [ogive::score::shaped]: loop body 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop_body]
def _root_.ogive.score.shaped_loop.body
  (pads : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ← 8#usize * p
    let i1 ← score.word pads i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) v
        p
    let v1 := index_mut_back i1
    ok (cont (iter1, v1))

/-- [ogive::score::shaped]: loop 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop]
def _root_.ogive.score.shaped_loop
  (iter : core.ops.range.Range Std.Usize) (pads : Slice Std.U8)
  (v : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, v1) => score.shaped_loop.body pads iter1 v1)
    (iter, v)

/-- [ogive::score::shaped]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.shaped
  (scale : score.Scale) (pads : Slice Std.U8) (dither : Slice Std.U8) :
  Result (Option (wipe.Wiped (Array Std.I64 3#usize)))
  := do
  let i ← gauss.Planes.words scale.planes
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let words ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := alloc.vec.Vec.len words
  let v1 ← score.shaped_loop { start := 0#usize, «end» := i1 } pads words
  let a := Array.repeat 256#usize 0#i32
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32) a
      1#usize
  let x ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v2
  let s := alloc.vec.Vec.deref v1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
  let (b, s2) ← gauss.Planes.sample scale.planes s s1
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let a1 := Array.repeat 3#usize 0#i64
    let out ←
      wipe.Wiped.new (Array.Insts.ZeroizeZeroize 3#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
    let v3 := deref_mut_back s2
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v3 0#usize
    let i2 ← score.pad_value a2 0#usize
    let a3 ← Array.update out 0#usize i2
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v3 0#usize
    let i3 ← score.pad_value a4 4#usize
    let a5 ← Array.update a3 1#usize i3
    let i4 ← score.word dither 0#usize
    let i5 ← lift (UScalar.hcast .I64 i4)
    let a6 ← Array.update a5 2#usize i5
    ok (some a6)
  else ok none

/-- [ogive::score::noise]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.noise
  (g : group.Group) (link1 : link.Link) (toss : Array Std.U8 64#usize)
  (j : Std.U16) :
  Result (Option (wipe.Wiped (Array Std.I64 3#usize)))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        115#u8, 99#u8, 111#u8, 114#u8, 101#u8, 45#u8, 112#u8, 97#u8, 100#u8
        ]))
  let f ← link.Link.stream link1 s
  let s1 ← lift (Array.to_slice toss)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let i ← gauss.Planes.words g.scale.planes
  let i1 ← 8#usize * i
  let pads ← frame.Framed.stream f2 i1
  let s2 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 100#u8, 105#u8, 116#u8, 104#u8, 101#u8, 114#u8 ]))
  let f3 ← link.Link.stream link1 s2
  let s3 ← lift (Array.to_slice toss)
  let f4 ← frame.Framed.part f3 s3
  let f5 ← frame.Framed.word f4 j
  let dither ← frame.Framed.secret 8#usize f5
  let s4 := alloc.vec.Vec.deref pads
  let s5 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) dither ()
  score.shaped g.scale s4 s5

/-- [ogive::score::TERMS]
    Source: 'ogive/src/score.rs' -/
@[global_simps, irreducible] def _root_.ogive.score.TERMS : Std.Usize := 20#usize

/-- [ogive::score::KAP]
    Source: 'ogive/src/score.rs' -/
@[global_simps, irreducible]
def _root_.ogive.score.KAP : Array Std.U128 2#usize :=
  Array.make 2#usize [
    15399092747990707263439768495925312656#u128,
    7532793738471517003159606440586690994#u128
    ]

/-- [ogive::score::RS]
    Source: 'ogive/src/score.rs' -/
@[global_simps, irreducible]
def _root_.ogive.score.RS : Std.U128 := 177063290163490348481642059157802705261#u128

/-- [ogive::score::RL]
    Source: 'ogive/src/score.rs' -/
@[global_simps, irreducible]
def _root_.ogive.score.RL : Std.U128 := 245461841629398282873184673143046618760#u128

/-- [ogive::score::{ogive::score::Scale}::new]: loop body 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop_body]
def _root_.ogive.score.Scale.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (series : Array Std.U128 20#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    20#usize)) (Array Std.U128 20#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done series)
  | some k =>
    let i ← lift (UScalar.cast .U128 k)
    let i1 ← i + 1#u128
    let i2 ← score.RL / i1
    let a ← Array.update series k i2
    ok (cont (iter1, a))

/-- [ogive::score::{ogive::score::Scale}::new]: loop 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop]
def _root_.ogive.score.Scale.new_loop
  (iter : core.ops.range.Range Std.Usize) (series : Array Std.U128 20#usize) :
  Result (Array Std.U128 20#usize)
  := do
  loop
    (fun (iter1, series1) => score.Scale.new_loop.body iter1 series1)
    (iter, series)

/-- [ogive::score::{ogive::score::Scale}::new]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.Scale.new (row : params.Row) : Result score.Scale := do
  let v ← lift (core.convert.num.FromU128U64.from row.v)
  let i ← row.bnd * row.bnd
  let square ← lift (core.convert.num.FromU128U64.from i)
  let series := Array.repeat 20#usize 0#u128
  let series1 ←
    score.Scale.new_loop { start := 0#usize, «end» := score.TERMS } series
  let i1 ← score.RL >>> 2#i32
  let i2 ← i1 / 600000000#u128
  let i3 ← lift (core.convert.num.FromU128U64.from row.level)
  let i4 ← 200000#u128 * i3
  let i5 ← 3#u128 * square
  let i6 ← i4 + i5
  let i7 ← i2 * i6
  let i8 ← i7 >>> 60#i32
  let i9 ← lift (UScalar.hcast .I128 i8)
  let i10 ← score.RL >>> 14#i32
  let i11 ← 96#u128 * v
  let i12 ← i10 / i11
  let i13 ← lift (UScalar.hcast .I128 i12)
  let i14 ← 288#u128 * v
  let i15 ← i14 * square
  let i16 ← lift (UScalar.cast .U64 i15)
  let i17 ← 225000000#u128 * v
  let i18 ← score.RS / i17
  let i19 ← lift (core.convert.num.FromUsizeBool.from (row.g = 4#u32))
  let i20 ← Array.index_usize score.KAP i19
  let i21 ← 65#u32 - row.g
  let i22 ← 1#u64 <<< 31#i32
  let p ← gauss.Planes.new (i22, 1#u64) 1#usize
  ok
    {
      c0 := i9,
      k1 := i13,
      m0 := i16,
      k2 := i18,
      kap := i20,
      shift := i21,
      series := series1,
      planes := p
    }

/-- [ogive::score::mul]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.mul (a : Std.U128) (b : Std.U128) : Result Std.U128 := do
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

/-- [ogive::score::isqrt]: loop body 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop_body]
def _root_.ogive.score.isqrt_loop.body
  (iter : core.ops.range.Range Std.I32) (x : Std.U128) (r : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U128 × Std.U128)
    Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done r)
  | some step =>
    let i ← 2#i32 * step
    let i1 ← 126#i32 - i
    let bit ← 1#u128 <<< i1
    let t ← lift (core.num.U128.wrapping_add r bit)
    let less ← lift (core.num.U128.wrapping_sub x t)
    let i2 ← lift (~~~ x)
    let i3 ← lift (i2 &&& t)
    let i4 ← lift (x ^^^ t)
    let i5 ← lift (~~~ i4)
    let i6 ← lift (i5 &&& less)
    let i7 ← lift (i3 ||| i6)
    let i8 ← i7 >>> 127#i32
    let borrow ← lift (UScalar.cast .U64 i8)
    let i9 ← lift (core.num.U64.wrapping_sub borrow 1#u64)
    let half ← core.hint.black_box i9
    let i10 ← lift (core.convert.num.FromU128U64.from half)
    let i11 ← i10 <<< 64#i32
    let i12 ← lift (core.convert.num.FromU128U64.from half)
    let take ← lift (i11 ||| i12)
    let i13 ← lift (t &&& take)
    let x1 ← lift (core.num.U128.wrapping_sub x i13)
    let i14 ← r >>> 1#i32
    let i15 ← lift (bit &&& take)
    let r1 ← lift (core.num.U128.wrapping_add i14 i15)
    ok (cont (iter1, x1, r1))

/-- [ogive::score::isqrt]: loop 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop]
def _root_.ogive.score.isqrt_loop
  (iter : core.ops.range.Range Std.I32) (x : Std.U128) (r : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, x1, r1) => score.isqrt_loop.body iter1 x1 r1)
    (iter, x, r)

/-- [ogive::score::isqrt]:
    Source: 'ogive/src/score.rs' -/
@[reducible]
def _root_.ogive.score.isqrt (x : Std.U128) : Result Std.U128 := do
  score.isqrt_loop { start := 0#i32, «end» := 64#i32 } x 0#u128

/-- [ogive::score::dither]: loop body 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop_body]
def _root_.ogive.score.dither_loop.body
  (a : Array Std.U128 20#usize) (z : Std.U128)
  (iter : core.ops.range.Range Std.Usize) (p : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some step =>
    let i ← score.TERMS - 1#usize
    let i1 ← i - step
    let i2 ← Array.index_usize a i1
    let i3 ← score.mul p z
    let p1 ← lift (core.num.U128.wrapping_sub i2 i3)
    ok (cont (iter1, p1))

/-- [ogive::score::dither]: loop 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop]
def _root_.ogive.score.dither_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U128 20#usize)
  (z : Std.U128) (p : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, p1) => score.dither_loop.body a z iter1 p1)
    (iter, p)

/-- [ogive::score::dither]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.dither (scale : score.Scale) (u : Std.U64) : Result Std.I128 := do
  let i ← lift (core.convert.num.FromU128U64.from u)
  let i1 ← i <<< 63#i32
  let z ← score.mul i1 scale.kap
  let i2 ← score.TERMS - 1#usize
  let p ← Array.index_usize scale.series i2
  let p1 ←
    score.dither_loop { start := 1#usize, «end» := score.TERMS } scale.series z
      p
  let i3 ← score.mul p1 z
  let i4 ← i3 >>> 62#i32
  ok (UScalar.hcast .I128 i4)

/-- [ogive::score::total]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.total
  (scale : score.Scale) (p : Std.I64) (s : Std.I64) (second : Std.I64)
  (u : Std.U64) :
  Result Std.I128
  := do
  let i ← lift (IScalar.hcast .U64 s)
  let i1 ← lift (core.num.U64.wrapping_mul i 100000000#u64)
  let room ← lift (core.num.U64.wrapping_sub scale.m0 i1)
  let i2 ← lift (core.convert.num.FromU128U64.from room)
  let i3 ← lift (core.num.U128.wrapping_mul i2 scale.k2)
  let i4 ← 1#u128 <<< 118#i32
  let i5 ← lift (core.num.U128.wrapping_sub i3 i4)
  let weight ← score.isqrt i5
  let i6 ← lift (core.convert.num.FromI128I64.from p)
  let i7 ← lift (core.num.I128.wrapping_mul i6 scale.k1)
  let shift ← i7 >>> 48#i32
  let i8 ← lift (UScalar.hcast .I128 weight)
  let i9 ← lift (core.convert.num.FromI128I64.from second)
  let i10 ← lift (core.num.I128.wrapping_mul i8 i9)
  let pad ← i10 >>> 59#i32
  let i11 ← lift (core.num.I128.wrapping_add scale.c0 shift)
  let i12 ← lift (core.num.I128.wrapping_sub i11 pad)
  let i13 ← score.dither scale u
  ok (core.num.I128.wrapping_add i12 i13)

/-- [ogive::score::dots]: loop body 1:
    Source: 'ogive/src/score.rs' -/
@[rust_loop_body]
def _root_.ogive.score.dots_loop0_loop0.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let a1 ← Slice.index_usize a l
    let i1 ← Array.index_usize a1 i
    let i2 ← lift (core.convert.num.FromI64I32.from i1)
    let a2 ← Slice.index_usize b l
    let i3 ← Array.index_usize a2 i
    let i4 ← lift (core.convert.num.FromI64I32.from i3)
    let i5 ← lift (core.num.I64.wrapping_mul i2 i4)
    let s1 ← lift (core.num.I64.wrapping_add s i5)
    ok (cont (iter1, s1))

/-- [ogive::score::dots]: loop 1:
    Source: 'ogive/src/score.rs' -/
@[rust_loop]
def _root_.ogive.score.dots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (s : Std.I64) (l : Std.Usize) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => score.dots_loop0_loop0.body a b l iter1 s1)
    (iter, s)

/-- [ogive::score::dots]: loop body 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop_body]
def _root_.ogive.score.dots_loop0.body
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (s : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some l =>
    let s1 ←
      score.dots_loop0_loop0 { start := 0#usize, «end» := 256#usize } a b s l
    ok (cont (iter1, s1))

/-- [ogive::score::dots]: loop 0:
    Source: 'ogive/src/score.rs' -/
@[rust_loop]
def _root_.ogive.score.dots_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.I32 256#usize))
  (b : Slice (Array Std.I32 256#usize)) (s : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, s1) => score.dots_loop0.body a b iter1 s1)
    (iter, s)

/-- [ogive::score::dots]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.dots
  (a : Slice (Array Std.I32 256#usize)) (b : Slice (Array Std.I32 256#usize)) :
  Result Std.I64
  := do
  let i := Slice.len a
  score.dots_loop0 { start := 0#usize, «end» := i } a b 0#i64

/-- [ogive::score::wt]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.wt
  (a : rime.parts.Vector) (b : rime.parts.Vector) : Result Std.I64 := do
  let s ← rime.parts.Vector.one a
  let s1 ← rime.parts.Vector.one b
  let i ← score.dots s s1
  let s2 ← rime.parts.Vector.two a
  let s3 ← rime.parts.Vector.two b
  let i1 ← score.dots s2 s3
  let i2 ← i1 <<< 5#i32
  ok (core.num.I64.wrapping_add i i2)

/-- [ogive::score::count]:
    Source: 'ogive/src/score.rs' -/
def _root_.ogive.score.count
  (scale : score.Scale) (y : rime.parts.Vector) (w : rime.parts.Vector)
  (noise : wipe.Wiped (Array Std.I64 3#usize)) :
  Result Std.I64
  := do
  let i ← score.wt y w
  let i1 ← score.wt w w
  let i2 ← Array.index_usize noise 1#usize
  let i3 ← Array.index_usize noise 2#usize
  let i4 ← lift (IScalar.hcast .U64 i3)
  let x ← score.total scale i i1 i2 i4
  let i5 ← Array.index_usize noise 0#usize
  let i6 ← lift (core.convert.num.FromI128I64.from i5)
  let i7 ← lift (core.num.I128.wrapping_sub x i6)
  let i8 ← i7 >>> scale.shift
  ok (IScalar.cast .I64 i8)

end ogive
