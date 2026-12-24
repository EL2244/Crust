-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::attempt::LIMB_BITS]
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[global_simps, irreducible] def _root_.glaze_helped.dealt.attempt.LIMB_BITS : Std.U32 := 17#u32

/-- [glaze_helped::dealt::attempt::LIMB]
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.attempt.LIMB : Result Std.U32 := do
  let i ← 1#u32 <<< dealt.attempt.LIMB_BITS
  i - 1#u32

/-- [glaze_helped::dealt::attempt::limits]: loop body 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.attempt.limits_loop.body
  (out : Array (Array Std.U32 16#usize) 2#usize) (l : Std.Usize) :
  Result (ControlFlow ((Array (Array Std.U32 16#usize) 2#usize) × Std.Usize)
    (Array (Array Std.U32 16#usize) 2#usize))
  := do
  if l < 13#usize
  then
    let a ← pingo.params.TAILS
    let i ← Array.index_usize a l
    let i1 ← i >>> 15#i32
    let (a1, index_mut_back) ← Array.index_mut_usize out 0#usize
    let i2 ← lift (UScalar.cast .U32 i1)
    let a2 ← Array.update a1 l i2
    let out1 := index_mut_back a2
    let (a3, index_mut_back1) ← Array.index_mut_usize out1 1#usize
    let i3 ← 1#u32 <<< dealt.attempt.LIMB_BITS
    let a4 ← Array.update a3 l i3
    let l1 ← l + 1#usize
    let a5 := index_mut_back1 a4
    ok (cont (a5, l1))
  else ok (done out)

/-- [glaze_helped::dealt::attempt::limits]: loop 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.attempt.limits_loop
  (out : Array (Array Std.U32 16#usize) 2#usize) (l : Std.Usize) :
  Result (Array (Array Std.U32 16#usize) 2#usize)
  := do
  loop
    (fun (out1, l1) => dealt.attempt.limits_loop.body out1 l1)
    (out, l)

/-- [glaze_helped::dealt::attempt::limits]:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
def _root_.glaze_helped.dealt.attempt.limits
  : Result (Array (Array Std.U32 16#usize) 2#usize) := do
  let a := Array.repeat 16#usize 2#u32
  let out := Array.repeat 2#usize a
  let out1 ← dealt.attempt.limits_loop out 0#usize
  let (a1, index_mut_back) ← Array.index_mut_usize out1 1#usize
  let i ← 1#u32 <<< 16#i32
  let a2 ← Array.update a1 13#usize i
  let out2 := index_mut_back a2
  let (a3, index_mut_back1) ← Array.index_mut_usize out2 1#usize
  let i1 ← 1#u32 <<< 10#i32
  let a4 ← Array.update a3 14#usize i1
  ok (index_mut_back1 a4)

/-- [glaze_helped::dealt::attempt::LIMITS]
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.attempt.LIMITS : Result (Array (Array Std.U32 16#usize) 2#usize) :=
  dealt.attempt.limits

/-- [glaze_helped::dealt::attempt::{impl core::ops::drop::Drop for glaze_helped::dealt::attempt::Fixed}::drop]:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
def _root_.glaze_helped.dealt.attempt.Fixed.Insts.CoreOpsDropDrop.drop
  (self : dealt.attempt.Fixed) : Result dealt.attempt.Fixed := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.u
  ok { self with u := a }

/-- [glaze_helped::dealt::attempt::fix]: loop body 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.attempt.fix_loop.body
  (b : Array Std.U8 6#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U32 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    2#usize)) (Array Std.U32 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some t =>
    let i ← 3#usize * t
    let i1 ← Array.index_usize b i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← 3#usize * t
    let i4 ← i3 + 1#usize
    let i5 ← Array.index_usize b i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← i6 <<< 8#i32
    let i8 ← lift (i2 ||| i7)
    let i9 ← 3#usize * t
    let i10 ← i9 + 2#usize
    let i11 ← Array.index_usize b i10
    let i12 ← lift (UScalar.cast .U32 i11)
    let i13 ← i12 <<< 16#i32
    let i14 ← lift (i8 ||| i13)
    let i15 ← dealt.attempt.LIMB
    let i16 ← lift (i14 &&& i15)
    let a1 ← Array.update a t i16
    ok (cont (iter1, a1))

/-- [glaze_helped::dealt::attempt::fix]: loop 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.attempt.fix_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 2#usize)
  (b : Array Std.U8 6#usize) :
  Result (Array Std.U32 2#usize)
  := do
  loop
    (fun (iter1, a1) => dealt.attempt.fix_loop.body b iter1 a1)
    (iter, a)

/-- [glaze_helped::dealt::attempt::fix]:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
def _root_.glaze_helped.dealt.attempt.fix
  (d : glaze.draw.Draw) : Result (dealt.attempt.Fixed × glaze.draw.Draw) := do
  let (f, d1) ← pingo.latent.fix d
  let a := Array.repeat 2#usize 0#u32
  let b := Array.repeat 6#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (d2, s1) ← glaze.draw.Draw.fill d1 s
  let b1 := to_slice_mut_back s1
  let a1 ← dealt.attempt.fix_loop { start := 0#usize, «end» := 2#usize } a b1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) b1
  ok ({ base := f, u := a1 }, d2)

/-- [glaze_helped::dealt::attempt::twist]:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
def _root_.glaze_helped.dealt.attempt.twist
  (tr : Array Std.U8 64#usize) (b : Std.Usize) (k : Std.Usize)
  (party : Std.Usize) :
  Result dealt.attempt.Twist
  := do
  let first := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut first)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) tr
      { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let input := Array.repeat 38#usize 0#u8
  let (s3, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) input
      { «end» := 32#usize }
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) tr
      { start := 32#usize }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let input1 := index_mut_back s5
  let (s6, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input1
      { start := 32#usize, «end» := 34#usize }
  let a ← pingo.hash.number b
  let s7 ← lift (Array.to_slice a)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  let input2 := index_mut_back1 s8
  let (s9, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) input2
      { start := 34#usize, «end» := 36#usize }
  let a1 ← pingo.hash.number k
  let s10 ← lift (Array.to_slice a1)
  let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
  let input3 := index_mut_back2 s11
  let (s12, index_mut_back3) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) input3
      { start := 36#usize }
  let a2 ← pingo.hash.number party
  let s13 ← lift (Array.to_slice a2)
  let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
  let l ← pingo.stream.Label.new (Rust.toStr "pingo/twist")
  let first1 := to_slice_mut_back s2
  let a3 := Array.repeat 4#usize first1
  let input4 := index_mut_back3 s14
  let s15 ← lift (Array.to_slice input4)
  let four ←
    pingo.stream.Four.new l a3
      (Array.make 4#usize [ 0#u64, 1#u64, 2#u64, 3#u64 ]) s15
  let (s16, _) ← pingo.stream.Four.block four
  let words ← Slice.index_usize s16 0#usize
  let rotation ← pingo.latent.twist tr b k party
  let i ← Array.index_usize words 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← dealt.attempt.LIMB
  let i3 ← lift (i1 &&& i2)
  let i4 ← Array.index_usize words 1#usize
  let i5 ← lift (UScalar.cast .U32 i4)
  let i6 ← dealt.attempt.LIMB
  let i7 ← lift (i5 &&& i6)
  ok
    {
      shifts := (Array.make 2#usize [ i3, i7 ]),
      rotation := { rotation with shift := 0#u64 }
    }

/-- [glaze_helped::dealt::attempt::{glaze_helped::dealt::attempt::Twist}::void]:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
def _root_.glaze_helped.dealt.attempt.Twist.void (self : dealt.attempt.Twist) : Result Bool := do
  pingo.latent.Twist.void self.rotation

/-- [glaze_helped::dealt::attempt::shell]: loop body 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.attempt.shell_loop.body
  (one : Std.U32) (two : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (l : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done l)
  | some j =>
    let i ← lift (UScalar.cast .U64 one)
    let a ← dealt.attempt.LIMITS
    let a1 ← Array.index_usize a 0#usize
    let i1 ← Array.index_usize a1 j
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← pingo.latent.below i i2
    let i4 ← lift (UScalar.cast .U64 two)
    let a2 ← dealt.attempt.LIMITS
    let a3 ← Array.index_usize a2 1#usize
    let i5 ← Array.index_usize a3 j
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← pingo.latent.below i4 i6
    let both ← lift (i3 &&& i7)
    let i8 ← lift (both &&& 1#u64)
    let l1 ← lift (core.num.U64.wrapping_add l i8)
    ok (cont (iter1, l1))

/-- [glaze_helped::dealt::attempt::shell]: loop 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.attempt.shell_loop
  (iter : core.ops.range.Range Std.Usize) (one : Std.U32) (two : Std.U32)
  (l : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, l1) => dealt.attempt.shell_loop.body one two iter1 l1)
    (iter, l)

/-- [glaze_helped::dealt::attempt::shell]:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
def _root_.glaze_helped.dealt.attempt.shell
  (u : Array Std.U32 2#usize) (shifts : Array Std.U32 2#usize) :
  Result Std.Usize
  := do
  let i ← Array.index_usize u 0#usize
  let i1 ← Array.index_usize shifts 0#usize
  let i2 ← lift (core.num.U32.wrapping_add i i1)
  let i3 ← dealt.attempt.LIMB
  let one ← lift (i2 &&& i3)
  let i4 ← Array.index_usize u 1#usize
  let i5 ← Array.index_usize shifts 1#usize
  let i6 ← lift (core.num.U32.wrapping_add i4 i5)
  let i7 ← dealt.attempt.LIMB
  let two ← lift (i6 &&& i7)
  let l ←
    dealt.attempt.shell_loop { start := 1#usize, «end» := pingo.params.SHELLS }
      one two 0#u64
  ok (UScalar.cast .Usize l)

/-- [glaze_helped::dealt::attempt::draw]: loop body 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.attempt.draw_loop.body
  (l : Std.Usize) (iter : core.ops.range.Range Std.Usize) (rank : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rank)
  | some j =>
    let i ← lift (l ^^^ j)
    let other ← lift (UScalar.hcast .I64 i)
    let i1 ← core.num.I64.wrapping_neg other
    let i2 ← lift (other ||| i1)
    let i3 ← i2 >>> 63#i32
    let i4 ← lift (~~~ i3)
    let i5 ← core.hint.black_box i4
    let i6 ← lift (IScalar.hcast .U64 i5)
    let a ← pingo.params.TAILS
    let i7 ← Array.index_usize a j
    let i8 ← i7 - 1#u64
    let i9 ← lift (i6 &&& i8)
    let rank1 ← lift (rank ||| i9)
    ok (cont (iter1, rank1))

/-- [glaze_helped::dealt::attempt::draw]: loop 0:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.attempt.draw_loop
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize) (rank : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, rank1) => dealt.attempt.draw_loop.body l iter1 rank1)
    (iter, rank)

/-- [glaze_helped::dealt::attempt::draw]:
    Source: 'glaze/helped/src/dealt/attempt.rs' -/
def _root_.glaze_helped.dealt.attempt.draw
  (d : glaze.draw.Draw) (f : dealt.attempt.Fixed) (t : dealt.attempt.Twist) :
  Result (glaze.latent.Latent × glaze.draw.Draw × dealt.attempt.Fixed)
  := do
  let l ← dealt.attempt.shell f.u t.shifts
  let rank ←
    dealt.attempt.draw_loop { start := 0#usize, «end» := pingo.params.SHELLS }
      l 0#u64
  let (l1, d1) ← pingo.latent.draw d { f.base with u := rank } t.rotation
  ok (l1, d1, { f with base := { f.base with u := rank } })

end glaze_helped
