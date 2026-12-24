-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::field::{impl core::default::Default for nunatak::field::Gf256}::default]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.CoreDefaultDefault.default : Result field.Gf256 := do
  let a ← core.default.DefaultArray.default 4#usize core.default.DefaultU64
  ok a

/-- Trait implementation: [nunatak::field::{impl core::default::Default for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.CoreDefaultDefault : core.default.Default field.Gf256
  := {
  default := field.Gf256.Insts.CoreDefaultDefault.default
}

/-- [nunatak::field::{impl core::clone::Clone for nunatak::field::Gf256}::clone]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.CoreCloneClone.clone
  (self : field.Gf256) : Result field.Gf256 := do
  ok self

/-- Trait implementation: [nunatak::field::{impl core::clone::Clone for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.CoreCloneClone : core.clone.Clone field.Gf256 := {
  clone := field.Gf256.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::field::{impl core::marker::Copy for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.CoreMarkerCopy : core.marker.Copy field.Gf256 := {
  cloneInst := field.Gf256.Insts.CoreCloneClone
}

/-- Trait implementation: [nunatak::field::{impl zeroize::DefaultIsZeroes for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  field.Gf256 := {
  coremarkerCopyInst := field.Gf256.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Gf256.Insts.CoreDefaultDefault
}

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::coin]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.coin
  (stream : mldsa.keccak.Stream) :
  Result (field.Gf256 × mldsa.keccak.Stream)
  := do
  let (a, stream1) ← hash.coin_words stream
  ok (a, stream1)

/-- [nunatak::field::word]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.word (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  let b := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let i ← «at» + 8#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let b1 := to_slice_mut_back s2
  ok (core.num.U64.from_le_bytes b1)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::from_bytes]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← field.word bytes i1
    let a1 ← Array.update a i i2
    ok (cont (iter1, a1))

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::from_bytes]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (a : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, a1) =>
      field.Gf256.Insts.NunatakFieldFieldU8.from_bytes_loop.body bytes iter1
      a1)
    (iter, a)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::from_bytes]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.from_bytes
  (bytes : Slice Std.U8) : Result (Option field.Gf256) := do
  let i := Slice.len bytes
  if i != 32#usize
  then ok none
  else
    let a := Array.repeat 4#usize 0#u64
    let a1 ←
      field.Gf256.Insts.NunatakFieldFieldU8.from_bytes_loop
        { start := 0#usize, «end» := 4#usize } bytes a
    ok (some a1)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.zero : Result field.Gf256 := do
  let a := Array.repeat 4#usize 0#u64
  ok a

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::draw]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.draw_loop.body
  (b : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let s ← lift (Array.to_slice b)
    let i1 ← 8#usize * i
    let i2 ← field.word s i1
    let a1 ← Array.update a i i2
    ok (cont (iter1, a1))

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::draw]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.draw_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 32#usize)
  (a : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, a1) => field.Gf256.Insts.NunatakFieldFieldU8.draw_loop.body b
      iter1 a1)
    (iter, a)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::draw]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.draw
  (stream : mldsa.keccak.Stream) :
  Result (field.Gf256 × mldsa.keccak.Stream)
  := do
  let b := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let a := Array.repeat 4#usize 0#u64
  let b1 := to_slice_mut_back s1
  let a1 ←
    field.Gf256.Insts.NunatakFieldFieldU8.draw_loop
      { start := 0#usize, «end» := 4#usize } b1 a
  ok (a1, stream1)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::to_bytes]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Gf256)
  (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Gf256 × (Slice
    Std.U8)) (Slice Std.U8))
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
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        { start := i1, «end» := i3 }
    let i4 ← Array.index_usize self i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := index_mut_back s2
    ok (cont (iter1, self, out1))

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::to_bytes]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Gf256)
  (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, self1, out1) =>
      field.Gf256.Insts.NunatakFieldFieldU8.to_bytes_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::to_bytes]:
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.to_bytes
  (self : field.Gf256) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  field.Gf256.Insts.NunatakFieldFieldU8.to_bytes_loop
    { start := 0#usize, «end» := 4#usize } self out

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::point]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.point
  (sid : Array Std.U8 64#usize) (input : Slice Std.U8) :
  Result field.Gf256
  := do
  let a ← hash.point_words sid input
  ok a

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::oracle_weights]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights_loop.body
  (words : alloc.vec.Vec (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Gf256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Gf256)) (alloc.vec.Vec field.Gf256))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) words i
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::oracle_weights]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights_loop
  (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec field.Gf256) :
  Result (alloc.vec.Vec field.Gf256)
  := do
  loop
    (fun (iter1, out1) =>
      field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights_loop.body words
      iter1 out1)
    (iter, out)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::oracle_weights]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights
  (sid : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec field.Gf256)
  := do
  let words ← hash.oracle_words sid first count
  let out := alloc.vec.Vec.with_capacity field.Gf256 count
  let i := alloc.vec.Vec.len words
  let out1 ←
    field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights_loop
      { start := 0#usize, «end» := i } words out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) words
  ok out1

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::weights]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.weights_loop.body
  (words : alloc.vec.Vec (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Gf256) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Gf256)) (alloc.vec.Vec field.Gf256))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
        4#usize)) words i
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::weights]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.weights_loop
  (iter : core.ops.range.Range Std.Usize)
  (words : alloc.vec.Vec (Array Std.U64 4#usize))
  (out : alloc.vec.Vec field.Gf256) :
  Result (alloc.vec.Vec field.Gf256)
  := do
  loop
    (fun (iter1, out1) =>
      field.Gf256.Insts.NunatakFieldFieldU8.weights_loop.body words iter1 out1)
    (iter, out)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::weights]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.weights
  (seed : Array Std.U8 32#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec field.Gf256)
  := do
  let words ← hash.weight_words seed count
  let out := alloc.vec.Vec.with_capacity field.Gf256 count
  let i := alloc.vec.Vec.len words
  let out1 ←
    field.Gf256.Insts.NunatakFieldFieldU8.weights_loop
      { start := 0#usize, «end» := i } words out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) words
  ok out1

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::scale]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.scale
  (self : field.Gf256) (b : Std.U8) : Result field.Gf256 := do
  let i ← lift (b &&& 1#u8)
  let i1 ← lift (UScalar.cast .U64 i)
  let m ← lift (core.num.U64.wrapping_sub 0#u64 i1)
  let i2 ← Array.index_usize self 0#usize
  let i3 ← lift (i2 &&& m)
  let i4 ← Array.index_usize self 1#usize
  let i5 ← lift (i4 &&& m)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← lift (i6 &&& m)
  let i8 ← Array.index_usize self 3#usize
  let i9 ← lift (i8 &&& m)
  ok (Array.make 4#usize [ i3, i5, i7, i9 ])

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::embed]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.embed
  (b : Std.U8) : Result field.Gf256 := do
  let i ← lift (b &&& 1#u8)
  let i1 ← lift (UScalar.cast .U64 i)
  ok (Array.make 4#usize [ i1, 0#u64, 0#u64, 0#u64 ])

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::is_node]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.is_node
  (self : field.Gf256) : Result Bool := do
  let i ← Array.index_usize self 1#usize
  let i1 ← Array.index_usize self 2#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize self 3#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← Array.index_usize self 0#usize
  let i6 ← 1#u64 <<< 16#i32
  ok ((i4 = 0#u64) && (i5 < i6))

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::node]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.node
  (i : Std.U32) : Result field.Gf256 := do
  let i1 ← lift (UScalar.cast .U64 i)
  ok (Array.make 4#usize [ i1, 0#u64, 0#u64, 0#u64 ])

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::is_zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.is_zero
  (self : field.Gf256) : Result Bool := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize self 1#usize
  let i2 ← lift (i ||| i1)
  let i3 ← Array.index_usize self 2#usize
  let i4 ← lift (i2 ||| i3)
  let i5 ← Array.index_usize self 3#usize
  let i6 ← lift (i4 ||| i5)
  ok (i6 = 0#u64)

/-- [nunatak::field::reduce]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.reduce_loop.body
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h)
  | some i =>
    let k ← 7#usize - i
    let t ← Array.index_usize h k
    let i1 ← t <<< 2#i32
    let i2 ← lift (t ^^^ i1)
    let i3 ← t <<< 5#i32
    let i4 ← lift (i2 ^^^ i3)
    let i5 ← t <<< 10#i32
    let i6 ← lift (i4 ^^^ i5)
    let i7 ← k - 4#usize
    let i8 ← Array.index_usize h i7
    let i9 ← lift (i8 ^^^ i6)
    let h1 ← Array.update h i7 i9
    let i10 ← t >>> 62#i32
    let i11 ← t >>> 59#i32
    let i12 ← lift (i10 ^^^ i11)
    let i13 ← t >>> 54#i32
    let i14 ← lift (i12 ^^^ i13)
    let i15 ← k - 3#usize
    let i16 ← Array.index_usize h1 i15
    let i17 ← lift (i16 ^^^ i14)
    let a ← Array.update h1 i15 i17
    ok (cont (iter1, a))

/-- [nunatak::field::reduce]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.reduce_loop
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, h1) => field.reduce_loop.body iter1 h1)
    (iter, h)

/-- [nunatak::field::reduce]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.reduce
  (h : Array Std.U64 8#usize) : Result (Array Std.U64 4#usize) := do
  let h1 ← field.reduce_loop { start := 0#usize, «end» := 4#usize } h
  let i ← Array.index_usize h1 0#usize
  let i1 ← Array.index_usize h1 1#usize
  let i2 ← Array.index_usize h1 2#usize
  let i3 ← Array.index_usize h1 3#usize
  ok (Array.make 4#usize [ i, i1, i2, i3 ])

/-- [nunatak::field::CLASSES]
    Source: 'nunatak/src/field.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.field.CLASSES : Array Std.U128 5#usize :=
  Array.make 5#usize [
    43907402183346898511403175152486220833#u128,
    87814804366693797022806350304972441666#u128,
    175629608733387594045612700609944883332#u128,
    10976850545836724627850793788121555208#u128,
    21953701091673449255701587576243110416#u128
    ]

/-- [nunatak::field::HOLES]
    Source: 'nunatak/src/field.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.field.HOLES : Array Std.U64 5#usize :=
  Array.make 5#usize [
    1190112520884487201#u64, 2380225041768974402#u64, 4760450083537948804#u64,
    9520900167075897608#u64, 595056260442243600#u64
    ]

/-- [nunatak::field::clmul]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.clmul_loop0.body
  (x : Std.U64) (y : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (xs : Array Std.U128 5#usize) (ys : Array Std.U128 10#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U128
    5#usize) × (Array Std.U128 10#usize)) ((Array Std.U128 5#usize) × (Array
    Std.U128 10#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (xs, ys))
  | some i =>
    let i1 ← Array.index_usize field.HOLES i
    let i2 ← lift (x &&& i1)
    let i3 ← lift (UScalar.cast .U128 i2)
    let a ← Array.update xs i i3
    let i4 ← Array.index_usize field.HOLES i
    let i5 ← lift (y &&& i4)
    let i6 ← lift (UScalar.cast .U128 i5)
    let ys1 ← Array.update ys i i6
    let i7 ← Array.index_usize ys1 i
    let i8 ← i + 5#usize
    let a1 ← Array.update ys1 i8 i7
    ok (cont (iter1, a, a1))

/-- [nunatak::field::clmul]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.clmul_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64) (y : Std.U64)
  (xs : Array Std.U128 5#usize) (ys : Array Std.U128 10#usize) :
  Result ((Array Std.U128 5#usize) × (Array Std.U128 10#usize))
  := do
  loop
    (fun (iter1, xs1, ys1) => field.clmul_loop0.body x y iter1 xs1 ys1)
    (iter, xs, ys)

/-- [nunatak::field::clmul]: loop body 2:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.clmul_loop1_loop0.body
  (xs : Array Std.U128 5#usize) (ys : Array Std.U128 10#usize) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (acc : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Array.index_usize xs i
    let i2 ← r + 5#usize
    let i3 ← i2 - i
    let i4 ← Array.index_usize ys i3
    let i5 ← lift (core.num.U128.wrapping_mul i1 i4)
    let acc1 ← lift (acc ^^^ i5)
    ok (cont (iter1, acc1))

/-- [nunatak::field::clmul]: loop 2:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.clmul_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (xs : Array Std.U128 5#usize)
  (ys : Array Std.U128 10#usize) (r : Std.Usize) (acc : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, acc1) => field.clmul_loop1_loop0.body xs ys r iter1 acc1)
    (iter, acc)

/-- [nunatak::field::clmul]: loop body 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.clmul_loop1.body
  (xs : Array Std.U128 5#usize) (ys : Array Std.U128 10#usize)
  (iter : core.ops.range.Range Std.Usize) (z : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some r =>
    let acc ←
      field.clmul_loop1_loop0 { start := 0#usize, «end» := 5#usize } xs ys r
        0#u128
    let i ← Array.index_usize field.CLASSES r
    let i1 ← lift (acc &&& i)
    let z1 ← lift (z ||| i1)
    ok (cont (iter1, z1))

/-- [nunatak::field::clmul]: loop 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.clmul_loop1
  (iter : core.ops.range.Range Std.Usize) (xs : Array Std.U128 5#usize)
  (ys : Array Std.U128 10#usize) (z : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, z1) => field.clmul_loop1.body xs ys iter1 z1)
    (iter, z)

/-- [nunatak::field::clmul]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.clmul (x : Std.U64) (y : Std.U64) : Result Std.U128 := do
  let xs := Array.repeat 5#usize 0#u128
  let ys := Array.repeat 10#usize 0#u128
  let (xs1, ys1) ←
    field.clmul_loop0 { start := 0#usize, «end» := 5#usize } x y xs ys
  field.clmul_loop1 { start := 0#usize, «end» := 5#usize } xs1 ys1 0#u128

/-- [nunatak::field::clmul2]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.clmul2
  (a0 : Std.U64) (a1 : Std.U64) (b0 : Std.U64) (b1 : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let lo ← field.clmul a0 b0
  let hi ← field.clmul a1 b1
  let i ← lift (a0 ^^^ a1)
  let i1 ← lift (b0 ^^^ b1)
  let i2 ← field.clmul i i1
  let i3 ← lift (i2 ^^^ lo)
  let mid ← lift (i3 ^^^ hi)
  let i4 ← lift (UScalar.cast .U64 lo)
  let i5 ← lo >>> 64#i32
  let i6 ← lift (UScalar.cast .U64 i5)
  let i7 ← lift (UScalar.cast .U64 mid)
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← lift (UScalar.cast .U64 hi)
  let i10 ← mid >>> 64#i32
  let i11 ← lift (UScalar.cast .U64 i10)
  let i12 ← lift (i9 ^^^ i11)
  let i13 ← hi >>> 64#i32
  let i14 ← lift (UScalar.cast .U64 i13)
  ok (Array.make 4#usize [ i4, i8, i12, i14 ])

/-- [nunatak::field::clmul4]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.clmul4_loop0.body
  (lo : Array Std.U64 4#usize) (hi : Array Std.U64 4#usize)
  (iter : core.ops.range.Range Std.Usize) (mid : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mid)
  | some i =>
    let i1 ← Array.index_usize lo i
    let i2 ← Array.index_usize hi i
    let i3 ← lift (i1 ^^^ i2)
    let i4 ← Array.index_usize mid i
    let i5 ← lift (i4 ^^^ i3)
    let a ← Array.update mid i i5
    ok (cont (iter1, a))

/-- [nunatak::field::clmul4]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.clmul4_loop0
  (iter : core.ops.range.Range Std.Usize) (lo : Array Std.U64 4#usize)
  (hi : Array Std.U64 4#usize) (mid : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, mid1) => field.clmul4_loop0.body lo hi iter1 mid1)
    (iter, mid)

/-- [nunatak::field::clmul4]: loop body 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.clmul4_loop1.body
  (lo : Array Std.U64 4#usize) (hi : Array Std.U64 4#usize)
  (mid : Array Std.U64 4#usize) (iter : core.ops.range.Range Std.Usize)
  (z : Array Std.U64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize)) (Array Std.U64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← Array.index_usize lo i
    let i2 ← Array.index_usize z i
    let i3 ← lift (i2 ^^^ i1)
    let z1 ← Array.update z i i3
    let i4 ← Array.index_usize mid i
    let i5 ← i + 2#usize
    let i6 ← Array.index_usize z1 i5
    let i7 ← lift (i6 ^^^ i4)
    let z2 ← Array.update z1 i5 i7
    let i8 ← Array.index_usize hi i
    let i9 ← i + 4#usize
    let i10 ← Array.index_usize z2 i9
    let i11 ← lift (i10 ^^^ i8)
    let a ← Array.update z2 i9 i11
    ok (cont (iter1, a))

/-- [nunatak::field::clmul4]: loop 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.clmul4_loop1
  (iter : core.ops.range.Range Std.Usize) (lo : Array Std.U64 4#usize)
  (hi : Array Std.U64 4#usize) (mid : Array Std.U64 4#usize)
  (z : Array Std.U64 8#usize) :
  Result (Array Std.U64 8#usize)
  := do
  loop
    (fun (iter1, z1) => field.clmul4_loop1.body lo hi mid iter1 z1)
    (iter, z)

/-- [nunatak::field::clmul4]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.clmul4
  (a : Array Std.U64 4#usize) (b : Array Std.U64 4#usize) :
  Result (Array Std.U64 8#usize)
  := do
  let i ← Array.index_usize a 0#usize
  let i1 ← Array.index_usize a 1#usize
  let i2 ← Array.index_usize b 0#usize
  let i3 ← Array.index_usize b 1#usize
  let lo ← field.clmul2 i i1 i2 i3
  let i4 ← Array.index_usize a 2#usize
  let i5 ← Array.index_usize a 3#usize
  let i6 ← Array.index_usize b 2#usize
  let i7 ← Array.index_usize b 3#usize
  let hi ← field.clmul2 i4 i5 i6 i7
  let i8 ← Array.index_usize a 0#usize
  let i9 ← Array.index_usize a 2#usize
  let i10 ← lift (i8 ^^^ i9)
  let i11 ← Array.index_usize a 1#usize
  let i12 ← Array.index_usize a 3#usize
  let i13 ← lift (i11 ^^^ i12)
  let i14 ← Array.index_usize b 0#usize
  let i15 ← Array.index_usize b 2#usize
  let i16 ← lift (i14 ^^^ i15)
  let i17 ← Array.index_usize b 1#usize
  let i18 ← Array.index_usize b 3#usize
  let i19 ← lift (i17 ^^^ i18)
  let mid ← field.clmul2 i10 i13 i16 i19
  let mid1 ←
    field.clmul4_loop0 { start := 0#usize, «end» := 4#usize } lo hi mid
  let z := Array.repeat 8#usize 0#u64
  field.clmul4_loop1 { start := 0#usize, «end» := 4#usize } lo hi mid1 z

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::mul]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.mul
  (self : field.Gf256) (other : field.Gf256) : Result field.Gf256 := do
  let a ← field.clmul4 self other
  let a1 ← field.reduce a
  ok a1

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::inv]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.inv_loop.body
  (self : field.Gf256) (iter : core.ops.range.Range Std.U32) (t : field.Gf256)
  :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × field.Gf256)
    field.Gf256)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done t)
  | some _ =>
    let g ← field.Gf256.Insts.NunatakFieldFieldU8.mul t t
    let t1 ← field.Gf256.Insts.NunatakFieldFieldU8.mul g self
    ok (cont (iter1, t1))

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::inv]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.inv_loop
  (iter : core.ops.range.Range Std.U32) (self : field.Gf256) (t : field.Gf256)
  :
  Result field.Gf256
  := do
  loop
    (fun (iter1, t1) => field.Gf256.Insts.NunatakFieldFieldU8.inv_loop.body
      self iter1 t1)
    (iter, t)

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::inv]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.inv
  (self : field.Gf256) : Result field.Gf256 := do
  let t ←
    field.Gf256.Insts.NunatakFieldFieldU8.inv_loop
      { start := 1#u32, «end» := 255#u32 } self self
  field.Gf256.Insts.NunatakFieldFieldU8.mul t t

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::neg]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.neg
  (self : field.Gf256) : Result field.Gf256 := do
  ok self

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::add]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.add
  (self : field.Gf256) (other : field.Gf256) : Result field.Gf256 := do
  let i ← Array.index_usize self 0#usize
  let i1 ← Array.index_usize other 0#usize
  let i2 ← lift (i ^^^ i1)
  let i3 ← Array.index_usize self 1#usize
  let i4 ← Array.index_usize other 1#usize
  let i5 ← lift (i3 ^^^ i4)
  let i6 ← Array.index_usize self 2#usize
  let i7 ← Array.index_usize other 2#usize
  let i8 ← lift (i6 ^^^ i7)
  let i9 ← Array.index_usize self 3#usize
  let i10 ← Array.index_usize other 3#usize
  let i11 ← lift (i9 ^^^ i10)
  ok (Array.make 4#usize [ i2, i5, i8, i11 ])

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::sub]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.sub
  (self : field.Gf256) (other : field.Gf256) : Result field.Gf256 := do
  field.Gf256.Insts.NunatakFieldFieldU8.add self other

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::one]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.one : Result field.Gf256 := do
  ok (Array.make 4#usize [ 1#u64, 0#u64, 0#u64, 0#u64 ])

/-- [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}::BYTES]
    Source: 'nunatak/src/field.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8.BYTES : Std.Usize := 32#usize

/-- [nunatak::field::{impl core::cmp::Eq for nunatak::field::Gf256}::assert_fields_are_eq]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Gf256) : Result Unit := do
  ok ()

/-- [nunatak::field::{impl core::cmp::PartialEq<nunatak::field::Gf256> for nunatak::field::Gf256}::eq]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Gf256.Insts.CoreCmpPartialEqGf256.eq
  (self : field.Gf256) (other : field.Gf256) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self other

/-- Trait implementation: [nunatak::field::{impl core::cmp::PartialEq<nunatak::field::Gf256> for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
impl_def field.Gf256.Insts.CoreCmpPartialEqGf256 : core.cmp.PartialEq
  field.Gf256 field.Gf256 := {
  eq := field.Gf256.Insts.CoreCmpPartialEqGf256.eq
  ne := core.cmp.PartialEq.ne.trait_default
    field.Gf256.Insts.CoreCmpPartialEqGf256
}

/-- Trait implementation: [nunatak::field::{impl core::cmp::Eq for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.CoreCmpEq : core.cmp.Eq field.Gf256 := {
  partialEqInst := field.Gf256.Insts.CoreCmpPartialEqGf256
  assert_fields_are_eq := field.Gf256.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [nunatak::field::{impl nunatak::field::Scalar for u8}::is_zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U8.Insts.NunatakFieldScalar.is_zero (self : Std.U8) : Result Bool := do
  let i ← lift (self &&& 1#u8)
  ok (i = 0#u8)

/-- [nunatak::field::{impl nunatak::field::Scalar for u8}::mul]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U8.Insts.NunatakFieldScalar.mul
  (self : Std.U8) (other : Std.U8) : Result Std.U8 := do
  let i ← lift (self &&& other)
  ok (i &&& 1#u8)

/-- [nunatak::field::{impl nunatak::field::Scalar for u8}::sub]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U8.Insts.NunatakFieldScalar.sub
  (self : Std.U8) (other : Std.U8) : Result Std.U8 := do
  let i ← lift (self ^^^ other)
  ok (i &&& 1#u8)

/-- [nunatak::field::{impl nunatak::field::Scalar for u8}::add]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U8.Insts.NunatakFieldScalar.add
  (self : Std.U8) (other : Std.U8) : Result Std.U8 := do
  let i ← lift (self ^^^ other)
  ok (i &&& 1#u8)

/-- [nunatak::field::{impl nunatak::field::Scalar for u8}::one]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U8.Insts.NunatakFieldScalar.one : Result Std.U8 := do
  ok 1#u8

/-- [nunatak::field::{impl nunatak::field::Scalar for u8}::zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U8.Insts.NunatakFieldScalar.zero : Result Std.U8 := do
  ok 0#u8

/-- Trait implementation: [nunatak::field::{impl nunatak::field::Scalar for u8}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.U8.Insts.NunatakFieldScalar : field.Scalar Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  zeroizeZeroizeInst := zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes
  zero := U8.Insts.NunatakFieldScalar.zero
  one := U8.Insts.NunatakFieldScalar.one
  add := U8.Insts.NunatakFieldScalar.add
  sub := U8.Insts.NunatakFieldScalar.sub
  mul := U8.Insts.NunatakFieldScalar.mul
  is_zero := U8.Insts.NunatakFieldScalar.is_zero
}

/-- Trait implementation: [nunatak::field::{impl nunatak::field::Field<u8> for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.NunatakFieldFieldU8 : field.Field field.Gf256 Std.U8 := {
  BYTES := ok field.Gf256.Insts.NunatakFieldFieldU8.BYTES
  coremarkerCopyInst := field.Gf256.Insts.CoreMarkerCopy
  corecmpEqInst := field.Gf256.Insts.CoreCmpEq
  zeroizeDefaultIsZeroesInst := field.Gf256.Insts.ZeroizeDefaultIsZeroes
  ScalarInst := U8.Insts.NunatakFieldScalar
  zero := field.Gf256.Insts.NunatakFieldFieldU8.zero
  one := field.Gf256.Insts.NunatakFieldFieldU8.one
  add := field.Gf256.Insts.NunatakFieldFieldU8.add
  sub := field.Gf256.Insts.NunatakFieldFieldU8.sub
  neg := field.Gf256.Insts.NunatakFieldFieldU8.neg
  mul := field.Gf256.Insts.NunatakFieldFieldU8.mul
  inv := field.Gf256.Insts.NunatakFieldFieldU8.inv
  is_zero := field.Gf256.Insts.NunatakFieldFieldU8.is_zero
  node := field.Gf256.Insts.NunatakFieldFieldU8.node
  is_node := field.Gf256.Insts.NunatakFieldFieldU8.is_node
  embed := field.Gf256.Insts.NunatakFieldFieldU8.embed
  scale := field.Gf256.Insts.NunatakFieldFieldU8.scale
  draw := field.Gf256.Insts.NunatakFieldFieldU8.draw
  coin := field.Gf256.Insts.NunatakFieldFieldU8.coin
  weights := field.Gf256.Insts.NunatakFieldFieldU8.weights
  oracle_weights := field.Gf256.Insts.NunatakFieldFieldU8.oracle_weights
  point := field.Gf256.Insts.NunatakFieldFieldU8.point
  to_bytes := field.Gf256.Insts.NunatakFieldFieldU8.to_bytes
  from_bytes := field.Gf256.Insts.NunatakFieldFieldU8.from_bytes
}

/-- [nunatak::field::{impl nunatak::field::Scalar for u32}::is_zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U32.Insts.NunatakFieldScalar.is_zero (self : Std.U32) : Result Bool := do
  ok (self = 0#u32)

/-- [nunatak::field::{impl nunatak::field::Scalar for u32}::mul]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U32.Insts.NunatakFieldScalar.mul
  (self : Std.U32) (other : Std.U32) : Result Std.U32 := do
  mldsa.ring.mul self other

/-- [nunatak::field::{impl nunatak::field::Scalar for u32}::sub]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U32.Insts.NunatakFieldScalar.sub
  (self : Std.U32) (other : Std.U32) : Result Std.U32 := do
  mldsa.ring.sub self other

/-- [nunatak::field::{impl nunatak::field::Scalar for u32}::add]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U32.Insts.NunatakFieldScalar.add
  (self : Std.U32) (other : Std.U32) : Result Std.U32 := do
  mldsa.ring.add self other

/-- [nunatak::field::{impl nunatak::field::Scalar for u32}::one]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U32.Insts.NunatakFieldScalar.one : Result Std.U32 := do
  ok 1#u32

/-- [nunatak::field::{impl nunatak::field::Scalar for u32}::zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.U32.Insts.NunatakFieldScalar.zero : Result Std.U32 := do
  ok 0#u32

/-- Trait implementation: [nunatak::field::{impl nunatak::field::Scalar for u32}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.U32.Insts.NunatakFieldScalar : field.Scalar Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  zeroizeZeroizeInst := zeroize.Zeroize.Blanket
    U32.Insts.ZeroizeDefaultIsZeroes
  zero := U32.Insts.NunatakFieldScalar.zero
  one := U32.Insts.NunatakFieldScalar.one
  add := U32.Insts.NunatakFieldScalar.add
  sub := U32.Insts.NunatakFieldScalar.sub
  mul := U32.Insts.NunatakFieldScalar.mul
  is_zero := U32.Insts.NunatakFieldScalar.is_zero
}

/-- Trait implementation: [nunatak::field::{impl core::marker::StructuralPartialEq for nunatak::field::Gf256}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.Gf256 := {
}

/-- [nunatak::field::DEGREE]
    Source: 'nunatak/src/field.rs' -/
@[global_simps, irreducible] def _root_.nunatak.field.DEGREE : Std.Usize := 11#usize

/-- [nunatak::field::ROOT]
    Source: 'nunatak/src/field.rs' -/
@[global_simps, irreducible] def _root_.nunatak.field.ROOT : Std.U32 := 2#u32

/-- [nunatak::field::ZETA]
    Source: 'nunatak/src/field.rs' -/
@[global_simps, irreducible] def _root_.nunatak.field.ZETA : Std.U32 := 4690951#u32

/-- [nunatak::field::{impl core::clone::Clone for nunatak::field::Fq11}::clone]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.CoreCloneClone.clone
  (self : field.Fq11) : Result field.Fq11 := do
  ok self

/-- Trait implementation: [nunatak::field::{impl core::clone::Clone for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.CoreCloneClone : core.clone.Clone field.Fq11 := {
  clone := field.Fq11.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [nunatak::field::{impl core::marker::Copy for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.CoreMarkerCopy : core.marker.Copy field.Fq11 := {
  cloneInst := field.Fq11.Insts.CoreCloneClone
}

/-- [nunatak::field::{impl core::default::Default for nunatak::field::Fq11}::default]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.CoreDefaultDefault.default : Result field.Fq11 := do
  let a ← core.default.DefaultArray.default 11#usize core.default.DefaultU32
  ok a

/-- Trait implementation: [nunatak::field::{impl core::default::Default for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.CoreDefaultDefault : core.default.Default field.Fq11 := {
  default := field.Fq11.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [nunatak::field::{impl core::marker::StructuralPartialEq for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq field.Fq11 := {
}

/-- [nunatak::field::{impl core::cmp::PartialEq<nunatak::field::Fq11> for nunatak::field::Fq11}::eq]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.CoreCmpPartialEqFq11.eq
  (self : field.Fq11) (other : field.Fq11) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 self other

/-- Trait implementation: [nunatak::field::{impl core::cmp::PartialEq<nunatak::field::Fq11> for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
impl_def field.Fq11.Insts.CoreCmpPartialEqFq11 : core.cmp.PartialEq field.Fq11
  field.Fq11 := {
  eq := field.Fq11.Insts.CoreCmpPartialEqFq11.eq
  ne := core.cmp.PartialEq.ne.trait_default
    field.Fq11.Insts.CoreCmpPartialEqFq11
}

/-- [nunatak::field::{impl core::cmp::Eq for nunatak::field::Fq11}::assert_fields_are_eq]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.CoreCmpEq.assert_fields_are_eq
  (self : field.Fq11) : Result Unit := do
  ok ()

/-- Trait implementation: [nunatak::field::{impl core::cmp::Eq for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.CoreCmpEq : core.cmp.Eq field.Fq11 := {
  partialEqInst := field.Fq11.Insts.CoreCmpPartialEqFq11
  assert_fields_are_eq := field.Fq11.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [nunatak::field::{impl zeroize::DefaultIsZeroes for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes
  field.Fq11 := {
  coremarkerCopyInst := field.Fq11.Insts.CoreMarkerCopy
  coredefaultDefaultInst := field.Fq11.Insts.CoreDefaultDefault
}

/-- [nunatak::field::power]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.power_loop.body
  (result : Std.U32) (base : Std.U32) (e : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if e > 0#u32
  then
    let i ← lift (e &&& 1#u32)
    let result1 ← if i = 1#u32
                  then mldsa.ring.mul result base
                  else ok result
    let base1 ← mldsa.ring.mul base base
    let e1 ← e >>> 1#i32
    ok (cont (result1, base1, e1))
  else ok (done result)

/-- [nunatak::field::power]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.power_loop
  (result : Std.U32) (base : Std.U32) (e : Std.U32) : Result Std.U32 := do
  loop
    (fun (result1, base1, e1) => field.power_loop.body result1 base1 e1)
    (result, base, e)

/-- [nunatak::field::power]:
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.power (x : Std.U32) (e : Std.U32) : Result Std.U32 := do
  field.power_loop 1#u32 x e

/-- [nunatak::field::{nunatak::field::Fq11}::frobenius]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.frobenius_loop.body
  (step : Std.U32) (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (factor : Std.U32) (c : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 × Std.U32
    × (Array Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← mldsa.ring.mul i1 factor
    let a ← Array.update c i i2
    let factor1 ← mldsa.ring.mul factor step
    ok (cont (iter1, self, factor1, a))

/-- [nunatak::field::{nunatak::field::Fq11}::frobenius]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.frobenius_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11) (step : Std.U32)
  (factor : Std.U32) (c : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, factor1, c1) => field.Fq11.frobenius_loop.body step
      iter1 self1 factor1 c1)
    (iter, self, factor, c)

/-- [nunatak::field::{nunatak::field::Fq11}::frobenius]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.frobenius
  (self : field.Fq11) (j : Std.Usize) : Result field.Fq11 := do
  let i ← lift (UScalar.cast .U32 j)
  let step ← field.power field.ZETA i
  let c := Array.repeat 11#usize 0#u32
  let c1 ←
    field.Fq11.frobenius_loop { start := 0#usize, «end» := field.DEGREE } self
      step 1#u32 c
  ok c1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::from_bytes]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.from_bytes_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U32 11#usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize) × Std.U32) ((Array Std.U32 11#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, bad))
  | some i =>
    let i1 ← 3#usize * i
    let i2 ← Slice.index_usize bytes i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← Slice.index_usize bytes i5
    let i7 ← lift (UScalar.cast .U32 i6)
    let i8 ← i7 <<< 8#i32
    let i9 ← lift (i3 ||| i8)
    let i10 ← 3#usize * i
    let i11 ← i10 + 2#usize
    let i12 ← Slice.index_usize bytes i11
    let i13 ← lift (UScalar.cast .U32 i12)
    let i14 ← i13 <<< 16#i32
    let i15 ← lift (i9 ||| i14)
    let c1 ← Array.update c i i15
    let i16 ← mldsa.ring.Q - 1#u32
    let i17 ← Array.index_usize c1 i
    let i18 ← lift (core.num.U32.wrapping_sub i16 i17)
    let i19 ← i18 >>> 31#i32
    let bad1 ← lift (bad ||| i19)
    ok (cont (iter1, c1, bad1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::from_bytes]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.from_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (c : Array Std.U32 11#usize) (bad : Std.U32) :
  Result ((Array Std.U32 11#usize) × Std.U32)
  := do
  loop
    (fun (iter1, c1, bad1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.from_bytes_loop.body bytes iter1 c1
      bad1)
    (iter, c, bad)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::from_bytes]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.from_bytes
  (bytes : Slice Std.U8) : Result (Option field.Fq11) := do
  let i := Slice.len bytes
  let i1 ← 3#usize * field.DEGREE
  if i != i1
  then ok none
  else
    let c := Array.repeat 11#usize 0#u32
    let (c1, bad) ←
      field.Fq11.Insts.NunatakFieldFieldU32.from_bytes_loop
        { start := 0#usize, «end» := field.DEGREE } bytes c 0#u32
    let b ← ct.open core.core.marker.CopyBool (bad = 0#u32)
    if b
    then ok (some c1)
    else ok none

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::to_bytes]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.to_bytes_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (out : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 × (Slice
    Std.U8)) (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let c ← Array.index_usize self i
    let i1 ← 3#usize * i
    let i2 ← lift (UScalar.cast .U8 c)
    let out1 ← Slice.update out i1 i2
    let i3 ← c >>> 8#i32
    let i4 ← 3#usize * i
    let i5 ← i4 + 1#usize
    let i6 ← lift (UScalar.cast .U8 i3)
    let out2 ← Slice.update out1 i5 i6
    let i7 ← c >>> 16#i32
    let i8 ← 3#usize * i
    let i9 ← i8 + 2#usize
    let i10 ← lift (UScalar.cast .U8 i7)
    let s ← Slice.update out2 i9 i10
    ok (cont (iter1, self, s))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::to_bytes]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.to_bytes_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, self1, out1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.to_bytes_loop.body iter1 self1
      out1)
    (iter, self, out)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::to_bytes]:
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.to_bytes
  (self : field.Fq11) (out : Slice Std.U8) : Result (Slice Std.U8) := do
  field.Fq11.Insts.NunatakFieldFieldU32.to_bytes_loop
    { start := 0#usize, «end» := field.DEGREE } self out

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::point]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.point
  (sid : Array Std.U8 64#usize) (input : Slice Std.U8) :
  Result field.Fq11
  := do
  let a ← hash.point_residues sid input
  ok a

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::oracle_weights]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.oracle_weights_loop.body
  (values : alloc.vec.Vec (Array Std.U32 11#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fq11) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq11)) (alloc.vec.Vec field.Fq11))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        11#usize)) values i
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::oracle_weights]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.oracle_weights_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (Array Std.U32 11#usize))
  (out : alloc.vec.Vec field.Fq11) :
  Result (alloc.vec.Vec field.Fq11)
  := do
  loop
    (fun (iter1, out1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.oracle_weights_loop.body values
      iter1 out1)
    (iter, out)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::oracle_weights]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.oracle_weights
  (sid : Array Std.U8 64#usize) (first : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec field.Fq11)
  := do
  let values ← hash.oracle_residues sid first count
  let out := alloc.vec.Vec.with_capacity field.Fq11 count
  let i := alloc.vec.Vec.len values
  let out1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.oracle_weights_loop
      { start := 0#usize, «end» := i } values out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      11#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      values
  ok out1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::weights]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.weights_loop.body
  (values : alloc.vec.Vec (Array Std.U32 11#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec field.Fq11) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fq11)) (alloc.vec.Vec field.Fq11))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        11#usize)) values i
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::weights]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.weights_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec (Array Std.U32 11#usize))
  (out : alloc.vec.Vec field.Fq11) :
  Result (alloc.vec.Vec field.Fq11)
  := do
  loop
    (fun (iter1, out1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.weights_loop.body values iter1
      out1)
    (iter, out)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::weights]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.weights
  (seed : Array Std.U8 32#usize) (count : Std.Usize) :
  Result (alloc.vec.Vec field.Fq11)
  := do
  let values ← hash.weight_residues seed count
  let out := alloc.vec.Vec.with_capacity field.Fq11 count
  let i := alloc.vec.Vec.len values
  let out1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.weights_loop
      { start := 0#usize, «end» := i } values out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      11#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      values
  ok out1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::coin]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.coin
  (stream : mldsa.keccak.Stream) :
  Result (field.Fq11 × mldsa.keccak.Stream)
  := do
  let (a, stream1) ← hash.coin_residues stream
  ok (a, stream1)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::draw]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.draw_loop.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (c : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array Std.U32 11#usize)) (mldsa.keccak.Stream × (Array Std.U32 11#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, c))
  | some i =>
    let (i1, stream1) ← hash.below_q stream
    let a ← Array.update c i i1
    ok (cont (iter1, stream1, a))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::draw]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.draw_loop
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (c : Array Std.U32 11#usize) :
  Result (mldsa.keccak.Stream × (Array Std.U32 11#usize))
  := do
  loop
    (fun (iter1, stream1, c1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.draw_loop.body iter1 stream1 c1)
    (iter, stream, c)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::draw]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.draw
  (stream : mldsa.keccak.Stream) :
  Result (field.Fq11 × mldsa.keccak.Stream)
  := do
  let c := Array.repeat 11#usize 0#u32
  let (stream1, c1) ←
    field.Fq11.Insts.NunatakFieldFieldU32.draw_loop
      { start := 0#usize, «end» := field.DEGREE } stream c
  ok (c1, stream1)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::scale]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.scale_loop.body
  (b : Std.U32) (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (c : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 × (Array
    Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← mldsa.ring.mul i1 b
    let a ← Array.update c i i2
    ok (cont (iter1, self, a))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::scale]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.scale_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11) (b : Std.U32)
  (c : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, c1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.scale_loop.body b iter1 self1 c1)
    (iter, self, c)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::scale]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.scale
  (self : field.Fq11) (b : Std.U32) : Result field.Fq11 := do
  let c := Array.repeat 11#usize 0#u32
  let c1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.scale_loop
      { start := 0#usize, «end» := field.DEGREE } self b c
  ok c1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::embed]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.embed
  (b : Std.U32) : Result field.Fq11 := do
  let c := Array.repeat 11#usize 0#u32
  let c1 ← Array.update c 0#usize b
  ok c1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_node]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (out_of_range : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 × Std.U32)
    (field.Fq11 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out_of_range))
  | some i =>
    let i1 ← mldsa.ring.Q - 1#u32
    let i2 ← Array.index_usize self i
    let i3 ← lift (core.num.U32.wrapping_sub i1 i2)
    let i4 ← Array.index_usize self i
    let i5 ← lift (i3 ||| i4)
    let i6 ← i5 >>> 31#i32
    let out_of_range1 ← lift (out_of_range ||| i6)
    ok (cont (iter1, self, out_of_range1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_node]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop0
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (out_of_range : Std.U32) :
  Result (field.Fq11 × Std.U32)
  := do
  loop
    (fun (iter1, self1, out_of_range1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop0.body iter1 self1
      out_of_range1)
    (iter, self, out_of_range)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_node]: loop body 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop1.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11) (high : Std.U32)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 × Std.U32)
    (field.Fq11 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, high))
  | some i =>
    let i1 ← Array.index_usize self i
    let high1 ← lift (high ||| i1)
    ok (cont (iter1, self, high1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_node]: loop 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop1
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11) (high : Std.U32)
  :
  Result (field.Fq11 × Std.U32)
  := do
  loop
    (fun (iter1, self1, high1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop1.body iter1 self1
      high1)
    (iter, self, high)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_node]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_node
  (self : field.Fq11) : Result Bool := do
  let (self1, out_of_range) ←
    field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop0
      { start := 0#usize, «end» := field.DEGREE } self 0#u32
  let (self2, high) ←
    field.Fq11.Insts.NunatakFieldFieldU32.is_node_loop1
      { start := 1#usize, «end» := field.DEGREE } self1 0#u32
  let i ← Array.index_usize self2 0#usize
  let i1 ← 1#u32 <<< 16#i32
  ok (((high = 0#u32) && (i < i1)) || (out_of_range != 0#u32))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::node]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.node
  (i : Std.U32) : Result field.Fq11 := do
  let i1 ← lift (UScalar.cast .U64 i)
  let i2 ← mldsa.ring.reduce i1
  field.Fq11.Insts.NunatakFieldFieldU32.embed i2

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_zero]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_zero_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11) (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← Array.index_usize self i
    let any1 ← lift (any ||| i1)
    ok (cont (iter1, self, any1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_zero]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_zero_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11) (any : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, self1, any1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.is_zero_loop.body iter1 self1 any1)
    (iter, self, any)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::is_zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.is_zero
  (self : field.Fq11) : Result Bool := do
  let any ←
    field.Fq11.Insts.NunatakFieldFieldU32.is_zero_loop
      { start := 0#usize, «end» := field.DEGREE } self 0#u32
  ok (any = 0#u32)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop0.body
  (b : Array Std.U32 11#usize) (iter : core.ops.range.Range Std.Usize)
  (wrapped : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wrapped)
  | some i =>
    let i1 ← Array.index_usize b i
    let i2 ← mldsa.ring.mul field.ROOT i1
    let a ← Array.update wrapped i i2
    ok (cont (iter1, a))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U32 11#usize)
  (wrapped : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, wrapped1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.mul_loop0.body b iter1 wrapped1)
    (iter, wrapped)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop body 2:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop0.body
  (a : Array Std.U32 11#usize) (b : Array Std.U32 11#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← k - i
    let i4 ← Array.index_usize b i3
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_mul i2 i5)
    let s1 ← lift (core.num.U64.wrapping_add s i6)
    ok (cont (iter1, s1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop 2:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 11#usize)
  (b : Array Std.U32 11#usize) (k : Std.Usize) (s : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, s1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop0.body a b k iter1
      s1)
    (iter, s)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop body 3:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop1.body
  (a : Array Std.U32 11#usize) (wrapped : Array Std.U32 11#usize)
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize) (s : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← k + field.DEGREE
    let i4 ← i3 - i
    let i5 ← Array.index_usize wrapped i4
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← lift (core.num.U64.wrapping_mul i2 i6)
    let s1 ← lift (core.num.U64.wrapping_add s i7)
    ok (cont (iter1, s1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop 3:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 11#usize)
  (wrapped : Array Std.U32 11#usize) (k : Std.Usize) (s : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, s1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop1.body a wrapped k
      iter1 s1)
    (iter, s)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop body 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1.body
  (a : Array Std.U32 11#usize) (b : Array Std.U32 11#usize)
  (wrapped : Array Std.U32 11#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some k =>
    let i ← k + 1#usize
    let s ←
      field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop0
        { start := 0#usize, «end» := i } a b k 0#u64
    let i1 ← k + 1#usize
    let s1 ←
      field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1_loop1
        { start := i1, «end» := field.DEGREE } a wrapped k s
    let i2 ← mldsa.ring.reduce s1
    let a1 ← Array.update c k i2
    ok (cont (iter1, a1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]: loop 1:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 11#usize)
  (b : Array Std.U32 11#usize) (wrapped : Array Std.U32 11#usize)
  (c : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, c1) => field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1.body a
      b wrapped iter1 c1)
    (iter, c)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::mul]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.mul
  (self : field.Fq11) (other : field.Fq11) : Result field.Fq11 := do
  let wrapped := Array.repeat 11#usize 0#u32
  let wrapped1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.mul_loop0
      { start := 0#usize, «end» := field.DEGREE } other wrapped
  let c := Array.repeat 11#usize 0#u32
  let c1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.mul_loop1
      { start := 0#usize, «end» := field.DEGREE } self other wrapped1 c
  ok c1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::one]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.one : Result field.Fq11 := do
  field.Fq11.Insts.NunatakFieldFieldU32.embed 1#u32

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::inv]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.inv_loop.body
  (self : field.Fq11) (iter : core.ops.range.Range Std.Usize)
  (rest : field.Fq11) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11)
    field.Fq11)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rest)
  | some j =>
    let f ← field.Fq11.frobenius self j
    let rest1 ← field.Fq11.Insts.NunatakFieldFieldU32.mul rest f
    ok (cont (iter1, rest1))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::inv]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.inv_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (rest : field.Fq11) :
  Result field.Fq11
  := do
  loop
    (fun (iter1, rest1) => field.Fq11.Insts.NunatakFieldFieldU32.inv_loop.body
      self iter1 rest1)
    (iter, rest)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::inv]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.inv
  (self : field.Fq11) : Result field.Fq11 := do
  let rest ← field.Fq11.Insts.NunatakFieldFieldU32.one
  let rest1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.inv_loop
      { start := 1#usize, «end» := field.DEGREE } self rest
  let f ← field.Fq11.Insts.NunatakFieldFieldU32.mul self rest1
  let norm ← Array.index_usize f 0#usize
  let i ← mldsa.ring.Q - 2#u32
  let i1 ← field.power norm i
  field.Fq11.Insts.NunatakFieldFieldU32.scale rest1 i1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::sub]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.sub_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (other : field.Fq11) (c : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 ×
    field.Fq11 × (Array Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize other i
    let i3 ← mldsa.ring.sub i1 i2
    let a ← Array.update c i i3
    ok (cont (iter1, self, other, a))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::sub]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.sub_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (other : field.Fq11) (c : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, other1, c1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.sub_loop.body iter1 self1 other1
      c1)
    (iter, self, other, c)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::sub]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.sub
  (self : field.Fq11) (other : field.Fq11) : Result field.Fq11 := do
  let c := Array.repeat 11#usize 0#u32
  let c1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.sub_loop
      { start := 0#usize, «end» := field.DEGREE } self other c
  ok c1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::zero]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.zero : Result field.Fq11 := do
  let a := Array.repeat 11#usize 0#u32
  ok a

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::neg]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.neg
  (self : field.Fq11) : Result field.Fq11 := do
  let f ← field.Fq11.Insts.NunatakFieldFieldU32.zero
  field.Fq11.Insts.NunatakFieldFieldU32.sub f self

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::add]: loop body 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop_body]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.add_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (other : field.Fq11) (c : Array Std.U32 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Fq11 ×
    field.Fq11 × (Array Std.U32 11#usize)) (Array Std.U32 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let i1 ← Array.index_usize self i
    let i2 ← Array.index_usize other i
    let i3 ← mldsa.ring.add i1 i2
    let a ← Array.update c i i3
    ok (cont (iter1, self, other, a))

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::add]: loop 0:
    Source: 'nunatak/src/field.rs' -/
@[rust_loop]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.add_loop
  (iter : core.ops.range.Range Std.Usize) (self : field.Fq11)
  (other : field.Fq11) (c : Array Std.U32 11#usize) :
  Result (Array Std.U32 11#usize)
  := do
  loop
    (fun (iter1, self1, other1, c1) =>
      field.Fq11.Insts.NunatakFieldFieldU32.add_loop.body iter1 self1 other1
      c1)
    (iter, self, other, c)

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::add]:
    Source: 'nunatak/src/field.rs' -/
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.add
  (self : field.Fq11) (other : field.Fq11) : Result field.Fq11 := do
  let c := Array.repeat 11#usize 0#u32
  let c1 ←
    field.Fq11.Insts.NunatakFieldFieldU32.add_loop
      { start := 0#usize, «end» := field.DEGREE } self other c
  ok c1

/-- [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}::BYTES]
    Source: 'nunatak/src/field.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32.BYTES : Result Std.Usize :=
  3#usize * field.DEGREE

/-- Trait implementation: [nunatak::field::{impl nunatak::field::Field<u32> for nunatak::field::Fq11}]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11.Insts.NunatakFieldFieldU32 : field.Field field.Fq11 Std.U32 := {
  BYTES := field.Fq11.Insts.NunatakFieldFieldU32.BYTES
  coremarkerCopyInst := field.Fq11.Insts.CoreMarkerCopy
  corecmpEqInst := field.Fq11.Insts.CoreCmpEq
  zeroizeDefaultIsZeroesInst := field.Fq11.Insts.ZeroizeDefaultIsZeroes
  ScalarInst := U32.Insts.NunatakFieldScalar
  zero := field.Fq11.Insts.NunatakFieldFieldU32.zero
  one := field.Fq11.Insts.NunatakFieldFieldU32.one
  add := field.Fq11.Insts.NunatakFieldFieldU32.add
  sub := field.Fq11.Insts.NunatakFieldFieldU32.sub
  neg := field.Fq11.Insts.NunatakFieldFieldU32.neg
  mul := field.Fq11.Insts.NunatakFieldFieldU32.mul
  inv := field.Fq11.Insts.NunatakFieldFieldU32.inv
  is_zero := field.Fq11.Insts.NunatakFieldFieldU32.is_zero
  node := field.Fq11.Insts.NunatakFieldFieldU32.node
  is_node := field.Fq11.Insts.NunatakFieldFieldU32.is_node
  embed := field.Fq11.Insts.NunatakFieldFieldU32.embed
  scale := field.Fq11.Insts.NunatakFieldFieldU32.scale
  draw := field.Fq11.Insts.NunatakFieldFieldU32.draw
  coin := field.Fq11.Insts.NunatakFieldFieldU32.coin
  weights := field.Fq11.Insts.NunatakFieldFieldU32.weights
  oracle_weights := field.Fq11.Insts.NunatakFieldFieldU32.oracle_weights
  point := field.Fq11.Insts.NunatakFieldFieldU32.point
  to_bytes := field.Fq11.Insts.NunatakFieldFieldU32.to_bytes
  from_bytes := field.Fq11.Insts.NunatakFieldFieldU32.from_bytes
}

end nunatak
