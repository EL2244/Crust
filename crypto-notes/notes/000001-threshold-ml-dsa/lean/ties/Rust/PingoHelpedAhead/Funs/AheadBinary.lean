-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.Pingo.Models
import Rust.PingoHelpedAhead.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::ahead::binary::{impl core::clone::Clone for glaze_helped::ahead::binary::Big}::clone]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.Insts.CoreCloneClone.clone
  (self : ahead.binary.Big) : Result ahead.binary.Big := do
  ok self

/-- Trait implementation: [glaze_helped::ahead::binary::{impl core::clone::Clone for glaze_helped::ahead::binary::Big}]
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.Big.Insts.CoreCloneClone : core.clone.Clone ahead.binary.Big
  := {
  clone := ahead.binary.Big.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::ahead::binary::{impl core::marker::Copy for glaze_helped::ahead::binary::Big}]
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.Big.Insts.CoreMarkerCopy : core.marker.Copy ahead.binary.Big
  := {
  cloneInst := ahead.binary.Big.Insts.CoreCloneClone
}

/-- [glaze_helped::ahead::binary::{impl core::default::Default for glaze_helped::ahead::binary::Big}::default]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.Insts.CoreDefaultDefault.default
  : Result ahead.binary.Big := do
  let a ← core.default.DefaultArray.default 8#usize core.default.DefaultU32
  ok a

/-- Trait implementation: [glaze_helped::ahead::binary::{impl core::default::Default for glaze_helped::ahead::binary::Big}]
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.Big.Insts.CoreDefaultDefault : core.default.Default
  ahead.binary.Big := {
  default := ahead.binary.Big.Insts.CoreDefaultDefault.default
}

/-- [glaze_helped::ahead::binary::{impl zeroize::Zeroize for glaze_helped::ahead::binary::Big}::zeroize]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.Insts.ZeroizeZeroize.zeroize
  (self : ahead.binary.Big) : Result ahead.binary.Big := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self
  ok a

/-- Trait implementation: [glaze_helped::ahead::binary::{impl zeroize::Zeroize for glaze_helped::ahead::binary::Big}]
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.Big.Insts.ZeroizeZeroize : zeroize.Zeroize ahead.binary.Big
  := {
  zeroize := ahead.binary.Big.Insts.ZeroizeZeroize.zeroize
}

/-- [glaze_helped::ahead::binary::HOLES]
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.binary.HOLES : Std.U64 := 1229782938247303441#u64

/-- [glaze_helped::ahead::binary::clmul]: loop body 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.clmul_loop0_loop0.body
  (x : Std.U32) (y : Std.U32) (r : Std.I32)
  (iter : core.ops.range.Range Std.I32) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 x)
    let i2 ← ahead.binary.HOLES <<< i
    let a ← lift (i1 &&& i2)
    let i3 ← lift (UScalar.cast .U64 y)
    let i4 ← r + 4#i32
    let i5 ← i4 - i
    let i6 ← i5 % 4#i32
    let i7 ← ahead.binary.HOLES <<< i6
    let b ← lift (i3 &&& i7)
    let i8 ← lift (core.num.U64.wrapping_mul a b)
    let sum1 ← lift (sum ^^^ i8)
    ok (cont (iter1, sum1))

/-- [glaze_helped::ahead::binary::clmul]: loop 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.clmul_loop0_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U32) (y : Std.U32)
  (r : Std.I32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => ahead.binary.clmul_loop0_loop0.body x y r iter1 sum1)
    (iter, sum)

/-- [glaze_helped::ahead::binary::clmul]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.clmul_loop0.body
  (x : Std.U32) (y : Std.U32) (iter : core.ops.range.Range Std.I32)
  (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some r =>
    let sum ←
      ahead.binary.clmul_loop0_loop0 { start := 0#i32, «end» := 4#i32 } x y r
        0#u64
    let i ← ahead.binary.HOLES <<< r
    let i1 ← lift (sum &&& i)
    let out1 ← lift (out ||| i1)
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::binary::clmul]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.clmul_loop0
  (iter : core.ops.range.Range Std.I32) (x : Std.U32) (y : Std.U32)
  (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => ahead.binary.clmul_loop0.body x y iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::clmul]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.clmul (x : Std.U32) (y : Std.U32) : Result Std.U64 := do
  ahead.binary.clmul_loop0 { start := 0#i32, «end» := 4#i32 } x y 0#u64

/-- [glaze_helped::ahead::binary::lower]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.lower_loop.body
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let c ← 14#usize - i
    let i1 ← Array.index_usize p c
    let i2 ← c - 8#usize
    let i3 ← Array.index_usize p i2
    let i4 ← lift (i3 ^^^ i1)
    let p1 ← Array.update p i2 i4
    let i5 ← Array.index_usize p1 c
    let i6 ← c - 7#usize
    let i7 ← Array.index_usize p1 i6
    let i8 ← lift (i7 ^^^ i5)
    let p2 ← Array.update p1 i6 i8
    let i9 ← Array.index_usize p2 c
    let i10 ← c - 5#usize
    let i11 ← Array.index_usize p2 i10
    let i12 ← lift (i11 ^^^ i9)
    let p3 ← Array.update p2 i10 i12
    let i13 ← Array.index_usize p3 c
    let i14 ← c - 4#usize
    let i15 ← Array.index_usize p3 i14
    let i16 ← lift (i15 ^^^ i13)
    let a ← Array.update p3 i14 i16
    ok (cont (iter1, a))

/-- [glaze_helped::ahead::binary::lower]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.lower_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U64 15#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, p1) => ahead.binary.lower_loop.body iter1 p1)
    (iter, p)

/-- [glaze_helped::ahead::binary::lower]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.lower
  (p : Array Std.U64 15#usize) : Result (Array Std.U64 15#usize) := do
  ahead.binary.lower_loop { start := 0#usize, «end» := 7#usize } p

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::ZERO]
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.ahead.binary.Big.ZERO : ahead.binary.Big :=
  let a := Array.repeat 8#usize 0#u32
  a

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::decode]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.decode_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← i % 4#usize
    let i4 ← 8#usize * i3
    let i5 ← i2 <<< i4
    let i6 ← i / 4#usize
    let i7 ← Array.index_usize out i6
    let i8 ← lift (i7 ||| i5)
    let a ← Array.update out i6 i8
    ok (cont (iter1, a))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::decode]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.decode_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => ahead.binary.Big.decode_loop.body b iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::decode]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.decode (b : Slice Std.U8) : Result ahead.binary.Big := do
  let out := Array.repeat 8#usize 0#u32
  let out1 ←
    ahead.binary.Big.decode_loop { start := 0#usize, «end» := 32#usize } b out
  ok out1

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::of_words]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.of_words_loop.body
  (w : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c / 2#usize
    let i1 ← Slice.index_usize w i
    let i2 ← c % 2#usize
    let i3 ← 32#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let a ← Array.update out c i5
    ok (cont (iter1, a))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::of_words]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.of_words_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U64)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => ahead.binary.Big.of_words_loop.body w iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::of_words]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.of_words
  (w : Slice Std.U64) : Result ahead.binary.Big := do
  let out := Array.repeat 8#usize 0#u32
  let out1 ←
    ahead.binary.Big.of_words_loop { start := 0#usize, «end» := 8#usize } w out
  ok out1

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::encode]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.encode_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : ahead.binary.Big)
  (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.binary.Big ×
    (Array Std.U8 32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← 4#usize * c
    let i1 ← 4#usize * c
    let i2 ← i1 + 4#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out
        { start := i, «end» := i2 }
    let i3 ← Array.index_usize self c
    let a ← lift (core.num.U32.to_le_bytes i3)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, self, out1))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::encode]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.encode_loop
  (iter : core.ops.range.Range Std.Usize) (self : ahead.binary.Big)
  (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, self1, out1) => ahead.binary.Big.encode_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::encode]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.encode
  (self : ahead.binary.Big) : Result (Array Std.U8 32#usize) := do
  let out := Array.repeat 32#usize 0#u8
  ahead.binary.Big.encode_loop { start := 0#usize, «end» := 8#usize } self out

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::plus]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.plus_loop.body
  (iter : core.ops.range.Range Std.Usize) (b : ahead.binary.Big)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.binary.Big ×
    (Array Std.U32 8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize b c
    let i1 ← Array.index_usize out c
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update out c i2
    ok (cont (iter1, b, a))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::plus]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.plus_loop
  (iter : core.ops.range.Range Std.Usize) (b : ahead.binary.Big)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, b1, out1) => ahead.binary.Big.plus_loop.body iter1 b1 out1)
    (iter, b, out)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::plus]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.plus
  (self : ahead.binary.Big) (b : ahead.binary.Big) :
  Result ahead.binary.Big
  := do
  let out ←
    ahead.binary.Big.plus_loop { start := 0#usize, «end» := 8#usize } b self
  ok out

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::double]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.double
  (self : ahead.binary.Big) : Result ahead.binary.Big := do
  let i ← Array.index_usize self 7#usize
  let i1 ← Array.index_usize self 0#usize
  let i2 ← Array.index_usize self 7#usize
  let i3 ← lift (i1 ^^^ i2)
  let i4 ← Array.index_usize self 1#usize
  let i5 ← Array.index_usize self 2#usize
  let i6 ← Array.index_usize self 7#usize
  let i7 ← lift (i5 ^^^ i6)
  let i8 ← Array.index_usize self 3#usize
  let i9 ← Array.index_usize self 7#usize
  let i10 ← lift (i8 ^^^ i9)
  let i11 ← Array.index_usize self 4#usize
  let i12 ← Array.index_usize self 5#usize
  let i13 ← Array.index_usize self 6#usize
  ok (Array.make 8#usize [ i, i3, i4, i7, i10, i11, i12, i13 ])

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::scale]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.scale_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.I32) (out : ahead.binary.Big)
  (x : ahead.binary.Big) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × ahead.binary.Big ×
    ahead.binary.Big) ahead.binary.Big)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← a >>> c
    let i1 ← lift (i &&& 1#u8)
    let out1 ← if i1 = 1#u8
               then ahead.binary.Big.plus out x
               else ok out
    let x1 ← ahead.binary.Big.double x
    ok (cont (iter1, out1, x1))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::scale]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.scale_loop
  (iter : core.ops.range.Range Std.I32) (a : Std.U8) (out : ahead.binary.Big)
  (x : ahead.binary.Big) :
  Result ahead.binary.Big
  := do
  loop
    (fun (iter1, out1, x1) => ahead.binary.Big.scale_loop.body a iter1 out1 x1)
    (iter, out, x)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::scale]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.Big.scale
  (self : ahead.binary.Big) (a : Std.U8) : Result ahead.binary.Big := do
  ahead.binary.Big.scale_loop { start := 0#i32, «end» := 8#i32 } a
    ahead.binary.Big.ZERO self

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop body 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.times_loop0_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : ahead.binary.Big) (b : ahead.binary.Big)
  (all : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.binary.Big ×
    ahead.binary.Big × (Array Std.U64 15#usize)) (ahead.binary.Big ×
    ahead.binary.Big × (Array Std.U64 15#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, b, all))
  | some j =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize b j
    let i3 ← ahead.binary.clmul i1 i2
    let i4 ← i + j
    let i5 ← Array.index_usize all i4
    let i6 ← lift (i5 ^^^ i3)
    let a ← Array.update all i4 i6
    ok (cont (iter1, self, b, a))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.times_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ahead.binary.Big)
  (b : ahead.binary.Big) (all : Array Std.U64 15#usize) (i : Std.Usize) :
  Result (ahead.binary.Big × ahead.binary.Big × (Array Std.U64 15#usize))
  := do
  loop
    (fun (iter1, self1, b1, all1) => ahead.binary.Big.times_loop0_loop0.body i
      iter1 self1 b1 all1)
    (iter, self, b, all)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.times_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : ahead.binary.Big)
  (b : ahead.binary.Big) (all : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ahead.binary.Big ×
    ahead.binary.Big × (Array Std.U64 15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let (self1, b1, all1) ←
      ahead.binary.Big.times_loop0_loop0 { start := 0#usize, «end» := 8#usize }
        self b all i
    ok (cont (iter1, self1, b1, all1))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.times_loop0
  (iter : core.ops.range.Range Std.Usize) (self : ahead.binary.Big)
  (b : ahead.binary.Big) (all : Array Std.U64 15#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, self1, b1, all1) => ahead.binary.Big.times_loop0.body iter1
      self1 b1 all1)
    (iter, self, b, all)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop body 3:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.times_loop1_loop0.body
  (all : Array Std.U64 15#usize) (iter : core.ops.range.Range Std.Usize)
  (next : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done next)
  | some c =>
    let i ← Array.index_usize all c
    let high ← i >>> 32#i32
    let i1 ← Array.index_usize all c
    let i2 ← lift (i1 &&& 4294967295#u64)
    let i3 ← high <<< 3#i32
    let i4 ← lift (i2 ^^^ i3)
    let i5 ← Array.index_usize next c
    let i6 ← lift (i5 ^^^ i4)
    let next1 ← Array.update next c i6
    let i7 ← high <<< 1#i32
    let i8 ← c + 1#usize
    let i9 ← Array.index_usize next1 i8
    let i10 ← lift (i9 ^^^ i7)
    let next2 ← Array.update next1 i8 i10
    let i11 ← c + 2#usize
    let i12 ← Array.index_usize next2 i11
    let i13 ← lift (i12 ^^^ high)
    let a ← Array.update next2 i11 i13
    ok (cont (iter1, a))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop 3:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.times_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (all : Array Std.U64 15#usize)
  (next : Array Std.U64 15#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, next1) => ahead.binary.Big.times_loop1_loop0.body all iter1
      next1)
    (iter, next)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop body 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.times_loop1.body
  (iter : core.ops.range.Range Std.I32) (all : Array Std.U64 15#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.U64
    15#usize)) (Array Std.U64 15#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done all)
  | some _ =>
    let next := Array.repeat 15#usize 0#u64
    let next1 ←
      ahead.binary.Big.times_loop1_loop0 { start := 0#usize, «end» := 8#usize }
        all next
    let next2 ← ahead.binary.lower next1
    ok (cont (iter1, next2))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.times_loop1
  (iter : core.ops.range.Range Std.I32) (all : Array Std.U64 15#usize) :
  Result (Array Std.U64 15#usize)
  := do
  loop
    (fun (iter1, all1) => ahead.binary.Big.times_loop1.body iter1 all1)
    (iter, all)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop body 4:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.times_loop2.body
  (all : Array Std.U64 15#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← Array.index_usize all c
    let i1 ← lift (UScalar.cast .U32 i)
    let a ← Array.update out c i1
    ok (cont (iter1, a))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]: loop 4:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.times_loop2
  (iter : core.ops.range.Range Std.Usize) (all : Array Std.U64 15#usize)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => ahead.binary.Big.times_loop2.body all iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::times]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.times
  (self : ahead.binary.Big) (b : ahead.binary.Big) :
  Result ahead.binary.Big
  := do
  let all := Array.repeat 15#usize 0#u64
  let all1 ←
    ahead.binary.Big.times_loop0 { start := 0#usize, «end» := 8#usize } self b
      all
  let all2 ← ahead.binary.lower all1
  let all3 ←
    ahead.binary.Big.times_loop1 { start := 0#i32, «end» := 2#i32 } all2
  let out := Array.repeat 8#usize 0#u32
  let out1 ←
    ahead.binary.Big.times_loop2 { start := 0#usize, «end» := 8#usize } all3
      out
  ok out1

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::of_bits]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.Big.of_bits_loop.body
  (values : Slice Std.U16) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    8#usize)) (Array Std.U32 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let «at» ← pingo.params.SCORE_BITS * a
    let i ← Slice.index_usize values a
    let i1 ← 1#u16 <<< pingo.params.SCORE_BITS
    let i2 ← i1 - 1#u16
    let i3 ← lift (i &&& i2)
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← «at» % 32#usize
    let x ← i4 <<< i5
    let i6 ← lift (UScalar.cast .U32 x)
    let i7 ← «at» / 32#usize
    let i8 ← Array.index_usize out i7
    let i9 ← lift (i8 ||| i6)
    let out1 ← Array.update out i7 i9
    let i10 ← x >>> 32#i32
    let i11 ← lift (UScalar.cast .U32 i10)
    let i12 ← «at» / 32#usize
    let i13 ← i12 + 1#usize
    let i14 ← Array.index_usize out1 i13
    let i15 ← lift (i14 ||| i11)
    let a1 ← Array.update out1 i13 i15
    ok (cont (iter1, a1))

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::of_bits]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.Big.of_bits_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U16)
  (out : Array Std.U32 8#usize) :
  Result (Array Std.U32 8#usize)
  := do
  loop
    (fun (iter1, out1) => ahead.binary.Big.of_bits_loop.body values iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::{glaze_helped::ahead::binary::Big}::of_bits]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.Big.of_bits
  (values : Slice Std.U16) : Result ahead.binary.Big := do
  let out := Array.repeat 8#usize 0#u32
  let i := Slice.len values
  let out1 ←
    ahead.binary.Big.of_bits_loop { start := 0#usize, «end» := i } values out
  ok out1

/-- [glaze_helped::ahead::binary::mul]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.mul_loop.body
  (b : Std.U8) (iter : core.ops.range.Range Std.I32) (out : Std.U8)
  (a : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U8 × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← b >>> c
    let i1 ← lift (i &&& 1#u8)
    let out1 ← if i1 = 1#u8
               then ok (out ^^^ a)
               else ok out
    let i2 ← a <<< 1#i32
    let i3 ← a >>> 7#i32
    let i4 ← core.num.U8.wrapping_neg i3
    let i5 ← lift (27#u8 &&& i4)
    let a1 ← lift (i2 ^^^ i5)
    ok (cont (iter1, out1, a1))

/-- [glaze_helped::ahead::binary::mul]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.mul_loop
  (iter : core.ops.range.Range Std.I32) (b : Std.U8) (out : Std.U8)
  (a : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1, a1) => ahead.binary.mul_loop.body b iter1 out1 a1)
    (iter, out, a)

/-- [glaze_helped::ahead::binary::mul]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.mul (a : Std.U8) (b : Std.U8) : Result Std.U8 := do
  ahead.binary.mul_loop { start := 0#i32, «end» := 8#i32 } b 0#u8 a

/-- [glaze_helped::ahead::binary::inverse]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.inverse_loop.body
  (iter : core.ops.range.Range Std.I32) (out : Std.U8) (square : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Std.U8 × Std.U8)
    Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done out)
  | some _ =>
    let square1 ← ahead.binary.mul square square
    let out1 ← ahead.binary.mul out square1
    ok (cont (iter1, out1, square1))

/-- [glaze_helped::ahead::binary::inverse]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.inverse_loop
  (iter : core.ops.range.Range Std.I32) (out : Std.U8) (square : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1, square1) => ahead.binary.inverse_loop.body iter1 out1
      square1)
    (iter, out, square)

/-- [glaze_helped::ahead::binary::inverse]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.inverse (a : Std.U8) : Result Std.U8 := do
  ahead.binary.inverse_loop { start := 1#i32, «end» := 8#i32 } 1#u8 a

/-- [glaze_helped::ahead::binary::lagrange]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.lagrange_loop.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != j
    then
      let i ← lift (UScalar.cast .U8 l)
      let i1 ← i + 1#u8
      let i2 ← lift (UScalar.cast .U8 l)
      let i3 ← i2 + 1#u8
      let i4 ← lift (UScalar.cast .U8 j)
      let i5 ← i4 + 1#u8
      let i6 ← lift (i3 ^^^ i5)
      let i7 ← ahead.binary.inverse i6
      let i8 ← ahead.binary.mul i1 i7
      let out1 ← ahead.binary.mul out i8
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::ahead::binary::lagrange]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => ahead.binary.lagrange_loop.body j iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::lagrange]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[reducible]
def _root_.glaze_helped.ahead.binary.lagrange (t : Std.Usize) (j : Std.Usize) : Result Std.U8 := do
  ahead.binary.lagrange_loop { start := 0#usize, «end» := t } j 1#u8

/-- [glaze_helped::ahead::binary::weights]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.weights_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ratio : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ratio)
  | some u =>
    let i1 ← lift (UScalar.cast .U8 i)
    let i2 ← i1 + 1#u8
    let i3 ← lift (UScalar.cast .U8 u)
    let i4 ← i3 + 1#u8
    let i5 ← lift (i2 ^^^ i4)
    let i6 ← lift (UScalar.cast .U8 u)
    let i7 ← i6 + 1#u8
    let i8 ← ahead.binary.inverse i7
    let i9 ← ahead.binary.mul i5 i8
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        ratio u
    let ratio1 := index_mut_back i9
    ok (cont (iter1, ratio1))

/-- [glaze_helped::ahead::binary::weights]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.weights_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (ratio : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, ratio1) => ahead.binary.weights_loop0.body i iter1 ratio1)
    (iter, ratio)

/-- [glaze_helped::ahead::binary::weights]: loop body 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.weights_loop1_loop0.body
  (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec Std.U8) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (phi : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phi)
  | some u =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i2 ← i1 >>> u
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          ratio u
      let phi1 ← ahead.binary.mul phi i4
      ok (cont (iter1, phi1))
    else ok (cont (iter1, phi))

/-- [glaze_helped::ahead::binary::weights]: loop 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.weights_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (ratio : alloc.vec.Vec Std.U8) (i : Std.Usize) (phi : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, phi1) => ahead.binary.weights_loop1_loop0.body v ratio i iter1
      phi1)
    (iter, phi)

/-- [glaze_helped::ahead::binary::weights]: loop body 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.weights_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let phi ←
      ahead.binary.weights_loop1_loop0 { start := 0#usize, «end» := i } v ratio
        i1 1#u8
    let out1 ← alloc.vec.Vec.push out phi
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::binary::weights]: loop 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.weights_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U32) (ratio : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => ahead.binary.weights_loop1.body i v ratio iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::weights]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.weights
  (s : pingo.seeds.Seeds) : Result (alloc.vec.Vec Std.U8) := do
  let ratio ← alloc.vec.from_elem core.clone.CloneU8 0#u8 s.t
  let ratio1 ←
    ahead.binary.weights_loop0 { start := 0#usize, «end» := s.t } s.me ratio
  let i := alloc.vec.Vec.len s.sets
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := alloc.vec.Vec.len s.sets
  ahead.binary.weights_loop1 { start := 0#usize, «end» := i1 } s.t s.sets
    ratio1 out

/-- [glaze_helped::ahead::binary::lanes]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.lanes_loop.body
  (s : pingo.seeds.Seeds) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize)) (Array Std.Usize 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← «from» + l
    let i1 := alloc.vec.Vec.len s.sets
    if i < i1
    then let i2 ← «from» + l
         let a ← Array.update out l i2
         ok (cont (iter1, a))
    else ok (cont (iter1, out))

/-- [glaze_helped::ahead::binary::lanes]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.lanes_loop
  (iter : core.ops.range.Range Std.Usize) (s : pingo.seeds.Seeds)
  («from» : Std.Usize) (out : Array Std.Usize 4#usize) :
  Result (Array Std.Usize 4#usize)
  := do
  loop
    (fun (iter1, out1) => ahead.binary.lanes_loop.body s «from» iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::lanes]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.lanes
  (s : pingo.seeds.Seeds) («from» : Std.Usize) :
  Result (Array Std.Usize 4#usize)
  := do
  let out := Array.repeat 4#usize «from»
  ahead.binary.lanes_loop { start := 0#usize, «end» := pingo.stream.LANES } s
    «from» out

/-- [glaze_helped::ahead::binary::turn]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.turn
  (s : pingo.seeds.Seeds) (i : Array Std.Usize 4#usize)
  (on : pingo.stream.Start) (four : pingo.stream.Four) :
  Result pingo.stream.Four
  := do
  let i1 ← Array.index_usize i 0#usize
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) s.seeds i1
  let i2 ← Array.index_usize i 1#usize
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) s.seeds i2
  let i3 ← Array.index_usize i 2#usize
  let a2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) s.seeds i3
  let i4 ← Array.index_usize i 3#usize
  let a3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) s.seeds i4
  let i5 ← Array.index_usize i 0#usize
  let i6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      s.groups i5
  let i7 ← Array.index_usize i 1#usize
  let i8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      s.groups i7
  let i9 ← Array.index_usize i 2#usize
  let i10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      s.groups i9
  let i11 ← Array.index_usize i 3#usize
  let i12 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      s.groups i11
  pingo.stream.Four.start four on (Array.make 4#usize [ a, a1, a2, a3 ])
    (Array.make 4#usize [ i6, i8, i10, i12 ])

/-- [glaze_helped::ahead::binary::kept]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.kept_loop.body
  (set : Std.U32) (w : Std.Usize) (signers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let i ← lift (~~~ set)
    let i1 ← 4#usize * w
    let i2 ← i1 + x
    let i3 ← i2 % signers
    let i4 ← i >>> i3
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← 16#usize * x
    let i8 ← 65535#u64 <<< i7
    let i9 ← i6 * i8
    let out1 ← lift (out ||| i9)
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::binary::kept]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.kept_loop
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32) (w : Std.Usize)
  (signers : Std.Usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => ahead.binary.kept_loop.body set w signers iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::kept]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.kept
  (set : Std.U32) (w : Std.Usize) (signers : Std.Usize) : Result Std.U64 := do
  if signers = 0#usize
  then ok core.num.U64.MAX
  else
    ahead.binary.kept_loop { start := 0#usize, «end» := 4#usize } set w signers
      0#u64

/-- [glaze_helped::ahead::binary::planes]: loop body 4:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0_loop0_loop0_loop0.body
  (words : Std.Usize) («from» : Std.Usize) (weight : Std.U8) (w : Std.Usize)
  (x : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← weight >>> c
    let i1 ← lift (i &&& 1#u8)
    if i1 = 1#u8
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) out
      let i2 ← c * words
      let i3 ← i2 + «from»
      let i4 ← i3 + w
      let (i5, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
          v i4
      let i6 ← lift (i5 ^^^ x)
      let v1 := index_mut_back i6
      let out1 := deref_mut_back v1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [glaze_helped::ahead::binary::planes]: loop 4:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (words : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) («from» : Std.Usize)
  (weight : Std.U8) (w : Std.Usize) (x : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) =>
      ahead.binary.planes_loop0_loop0_loop0_loop0_loop0.body words «from»
      weight w x iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::planes]: loop body 3:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0_loop0_loop0.body
  (v : alloc.vec.Vec Std.U32) (words : Std.Usize) (signers : Std.Usize)
  (i : Array Std.Usize 4#usize) (block : Slice (Array Std.U64 4#usize))
  («from» : Std.Usize) (l : Std.Usize) (weight : Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some w =>
    let a ← Slice.index_usize block w
    let i1 ← Array.index_usize a l
    let i2 ← Array.index_usize i l
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← «from» + w
    let i5 ← ahead.binary.kept i3 i4 signers
    let x ← lift (i1 &&& i5)
    let out1 ←
      ahead.binary.planes_loop0_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := 8#usize } words out «from» weight w x
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::binary::planes]: loop 3:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (words : Std.Usize) (signers : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (i : Array Std.Usize 4#usize) (block : Slice (Array Std.U64 4#usize))
  («from» : Std.Usize) (l : Std.Usize) (weight : Std.U8) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => ahead.binary.planes_loop0_loop0_loop0_loop0.body v
      words signers i block «from» l weight iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::planes]: loop body 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0_loop0.body
  (v : alloc.vec.Vec Std.U32) (phi : Slice Std.U8) (words : Std.Usize)
  (signers : Std.Usize) (step : Std.Usize) (i : Array Std.Usize 4#usize)
  (block : Slice (Array Std.U64 4#usize)) («from» : Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i1 ← pingo.stream.LANES * step
    let i2 ← i1 + l
    let i3 := alloc.vec.Vec.len v
    let weight ←
      if i2 < i3
      then do
           let i4 ← Array.index_usize i l
           Slice.index_usize phi i4
      else ok 0#u8
    let out1 ←
      ahead.binary.planes_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := count } v words signers out i block «from»
        l weight
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::binary::planes]: loop 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (phi : Slice Std.U8) (words : Std.Usize) (signers : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) (step : Std.Usize)
  (i : Array Std.Usize 4#usize) (block : Slice (Array Std.U64 4#usize))
  («from» : Std.Usize) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => ahead.binary.planes_loop0_loop0_loop0.body v phi
      words signers step i block «from» count iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::planes]: loop body 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0.body
  (v : alloc.vec.Vec Std.U32) (phi : Slice Std.U8) (words : Std.Usize)
  (signers : Std.Usize) (step : Std.Usize) (i : Array Std.Usize 4#usize)
  (iter : core.ops.range.Range Std.Usize) (four : pingo.stream.Four)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.stream.Four ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (pingo.stream.Four ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (four, out))
  | some part =>
    let (block, four1) ← pingo.stream.Four.block four
    let «from» ← pingo.stream.WORDS * part
    let i1 ← words - «from»
    let count ←
      if i1 < pingo.stream.WORDS
      then words - «from»
      else ok pingo.stream.WORDS
    let out1 ←
      ahead.binary.planes_loop0_loop0_loop0
        { start := 0#usize, «end» := pingo.stream.LANES } v phi words signers
        out step i block «from» count
    ok (cont (iter1, four1, out1))

/-- [glaze_helped::ahead::binary::planes]: loop 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (phi : Slice Std.U8) (words : Std.Usize) (signers : Std.Usize)
  (four : pingo.stream.Four) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (step : Std.Usize) (i : Array Std.Usize 4#usize) :
  Result (pingo.stream.Four × (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, four1, out1) => ahead.binary.planes_loop0_loop0.body v phi
      words signers step i iter1 four1 out1)
    (iter, four, out)

/-- [glaze_helped::ahead::binary::planes]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.planes_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U64) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.I64) (f : pingo.field.Fe) (phi : Slice Std.U8)
  (words : Std.Usize) (signers : Std.Usize) (on : pingo.stream.Start)
  (iter : core.ops.range.Range Std.Usize) (four : pingo.stream.Four)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pingo.stream.Four ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some step =>
    let i3 ← pingo.stream.LANES * step
    let i4 ←
      ahead.binary.lanes
        {
          t := i,
          f := i1,
          me := i2,
          sets := v,
          groups := v1,
          seeds := v2,
          weights := v3,
          unscale := f
        } i3
    let four1 ←
      ahead.binary.turn
        {
          t := i,
          f := i1,
          me := i2,
          sets := v,
          groups := v1,
          seeds := v2,
          weights := v3,
          unscale := f
        } i4 on four
    let i5 ← core.num.Usize.div_ceil words pingo.stream.WORDS
    let (four2, out1) ←
      ahead.binary.planes_loop0_loop0 { start := 0#usize, «end» := i5 } v phi
        words signers four1 out step i4
    ok (cont (iter1, four2, out1))

/-- [glaze_helped::ahead::binary::planes]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.planes_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize)) (v3 : alloc.vec.Vec Std.I64)
  (f : pingo.field.Fe) (phi : Slice Std.U8) (words : Std.Usize)
  (signers : Std.Usize) (on : pingo.stream.Start) (four : pingo.stream.Four)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, four1, out1) => ahead.binary.planes_loop0.body i i1 i2 v v1 v2
      v3 f phi words signers on iter1 four1 out1)
    (iter, four, out)

/-- [glaze_helped::ahead::binary::planes]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.planes
  (s : pingo.seeds.Seeds) (phi : Slice Std.U8) (label : Str)
  (input : Slice Std.U8) (words : Std.Usize) (signers : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let l ← pingo.stream.Label.new label
  let on ← pingo.stream.Label.on l input
  let four ← pingo.stream.Four.idle
  let i ← 8#usize * words
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := alloc.vec.Vec.len s.sets
  let i2 ← core.num.Usize.div_ceil i1 pingo.stream.LANES
  ahead.binary.planes_loop0 { start := 0#usize, «end» := i2 } s.t s.f 
    s.me s.sets s.groups s.seeds s.weights s.unscale phi words signers on four
    out

/-- [glaze_helped::ahead::binary::stacked]: loop body 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.stacked_loop0_loop0.body
  (p : Slice Std.U64) (count : Std.Usize) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec ahead.binary.Big))) (zeroize.Zeroizing (alloc.vec.Vec
    ahead.binary.Big)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) out
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v e
    let b1 ← ahead.binary.Big.double b
    let i1 ← 7#usize - i
    let i2 ← i1 * 4#usize
    let i3 ← i2 * count
    let i4 ← 4#usize * e
    let i5 ← i3 + i4
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) p
        { start := i5 }
    let b2 ← ahead.binary.Big.of_words s
    let b3 ← ahead.binary.Big.plus b1 b2
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v1 e
    let v2 := index_mut_back b3
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::binary::stacked]: loop 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.stacked_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U64)
  (count : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) (e : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  loop
    (fun (iter1, out1) => ahead.binary.stacked_loop0_loop0.body p count e iter1
      out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::stacked]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.stacked_loop0.body
  (p : Slice Std.U64) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec ahead.binary.Big))) (zeroize.Zeroizing (alloc.vec.Vec
    ahead.binary.Big)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let out1 ←
      ahead.binary.stacked_loop0_loop0 { start := 0#usize, «end» := 8#usize } p
        count out e
    ok (cont (iter1, out1))

/-- [glaze_helped::ahead::binary::stacked]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.stacked_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U64)
  (count : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  loop
    (fun (iter1, out1) => ahead.binary.stacked_loop0.body p count iter1 out1)
    (iter, out)

/-- [glaze_helped::ahead::binary::stacked]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.stacked
  (p : Slice Std.U64) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  let v ←
    alloc.vec.from_elem ahead.binary.Big.Insts.CoreCloneClone
      ahead.binary.Big.ZERO count
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) v
  ahead.binary.stacked_loop0 { start := 0#usize, «end» := count } p count out

/-- [glaze_helped::ahead::binary::common]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.common
  (s : pingo.seeds.Seeds) (phi : Slice Std.U8) (label : Str)
  (input : Slice Std.U8) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  let i ← 4#usize * count
  let z ← ahead.binary.planes s phi label input i 0#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  ahead.binary.stacked s1 count

/-- [glaze_helped::ahead::binary::slotted]: loop body 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.slotted_loop0_loop0_loop0.body
  (p : Slice Std.U64) (words : Std.Usize) (signers : Std.Usize) (k : Std.Usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U16))) (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some a =>
    let i1 ← k * signers
    let slot ← i1 + a
    let i2 ← 7#usize - i
    let i3 ← i2 * words
    let i4 ← slot / 4#usize
    let i5 ← i3 + i4
    let i6 ← Slice.index_usize p i5
    let i7 ← slot % 4#usize
    let i8 ← 16#usize * i7
    let i9 ← i6 >>> i8
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) values
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) v
        a
    let i10 ← lift (UScalar.cast .U16 i9)
    let v1 := index_mut_back i10
    let values1 := deref_mut_back v1
    ok (cont (iter1, values1))

/-- [glaze_helped::ahead::binary::slotted]: loop 2:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.slotted_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U64)
  (words : Std.Usize) (signers : Std.Usize)
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) (k : Std.Usize)
  (i : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U16))
  := do
  loop
    (fun (iter1, values1) => ahead.binary.slotted_loop0_loop0_loop0.body p
      words signers k i iter1 values1)
    (iter, values)

/-- [glaze_helped::ahead::binary::slotted]: loop body 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.slotted_loop0_loop0.body
  (p : Slice Std.U64) (words : Std.Usize) (signers : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec ahead.binary.Big)) × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U16))) ((zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, values))
  | some i =>
    let values1 ←
      ahead.binary.slotted_loop0_loop0_loop0
        { start := 0#usize, «end» := signers } p words signers values k i
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) out
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v k
    let b1 ← ahead.binary.Big.double b
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U16.Insts.ZeroizeDefaultIsZeroes)) values1
    let s := alloc.vec.Vec.deref v1
    let b2 ← ahead.binary.Big.of_bits s
    let b3 ← ahead.binary.Big.plus b1 b2
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize
        ahead.binary.Big.Insts.ZeroizeZeroize) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ahead.binary.Big) v2 k
    let v3 := index_mut_back b3
    let out1 := deref_mut_back v3
    ok (cont (iter1, out1, values1))

/-- [glaze_helped::ahead::binary::slotted]: loop 1:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.slotted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U64)
  (words : Std.Usize) (signers : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) (k : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U16)))
  := do
  loop
    (fun (iter1, out1, values1) => ahead.binary.slotted_loop0_loop0.body p
      words signers k iter1 out1 values1)
    (iter, out, values)

/-- [glaze_helped::ahead::binary::slotted]: loop body 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.ahead.binary.slotted_loop0.body
  (p : Slice Std.U64) (words : Std.Usize) (signers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec ahead.binary.Big)) × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U16))) (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (out1, values1) ←
      ahead.binary.slotted_loop0_loop0 { start := 0#usize, «end» := 8#usize } p
        words signers out values k
    ok (cont (iter1, out1, values1))

/-- [glaze_helped::ahead::binary::slotted]: loop 0:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
@[rust_loop]
def _root_.glaze_helped.ahead.binary.slotted_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U64)
  (words : Std.Usize) (signers : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  (values : zeroize.Zeroizing (alloc.vec.Vec Std.U16)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  loop
    (fun (iter1, out1, values1) => ahead.binary.slotted_loop0.body p words
      signers iter1 out1 values1)
    (iter, out, values)

/-- [glaze_helped::ahead::binary::slotted]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.slotted
  (p : Slice Std.U64) (words : Std.Usize) (signers : Std.Usize)
  (attempts : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  let v ←
    alloc.vec.from_elem ahead.binary.Big.Insts.CoreCloneClone
      ahead.binary.Big.ZERO attempts
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      ahead.binary.Big.Insts.ZeroizeZeroize) v
  let v1 ← alloc.vec.from_elem core.clone.CloneU16 0#u16 signers
  let values ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes)) v1
  ahead.binary.slotted_loop0 { start := 0#usize, «end» := attempts } p words
    signers out values

/-- [glaze_helped::ahead::binary::bits]:
    Source: 'glaze/helped/src/ahead/binary.rs' -/
def _root_.glaze_helped.ahead.binary.bits
  (s : pingo.seeds.Seeds) (phi : Slice Std.U8) (label : Str)
  (input : Slice Std.U8) (signers : Std.Usize) (attempts : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec ahead.binary.Big))
  := do
  let i ← signers * attempts
  let words ← core.num.Usize.div_ceil i 4#usize
  let z ← ahead.binary.planes s phi label input words signers
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) z
  let s1 := alloc.vec.Vec.deref v
  ahead.binary.slotted s1 words signers attempts

end glaze_helped
