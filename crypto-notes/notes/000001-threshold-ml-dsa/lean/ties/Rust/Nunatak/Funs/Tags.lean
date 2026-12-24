-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.Field
import Rust.Nunatak.Funs.Params
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::tags::FIELD_BYTES]
    Source: 'nunatak/src/tags.rs' -/
@[global_simps, irreducible] def _root_.nunatak.tags.FIELD_BYTES : Std.Usize := 32#usize

/-- [nunatak::tags::TAG_BYTES]
    Source: 'nunatak/src/tags.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.tags.TAG_BYTES : Result Std.Usize := 3#usize * params.TAG_ROWS

/-- [nunatak::tags::adjoint]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.adjoint_loop.body
  (v : Slice Std.U32) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← «from» + 256#usize
    let i1 ← i - j
    let i2 ← Slice.index_usize v i1
    let i3 ← mldsa.ring.sub 0#u32 i2
    let a1 ← Array.update a j i3
    ok (cont (iter1, a1))

/-- [nunatak::tags::adjoint]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.adjoint_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  («from» : Std.Usize) (a : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, a1) => tags.adjoint_loop.body v «from» iter1 a1)
    (iter, a)

/-- [nunatak::tags::adjoint]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.adjoint
  (v : Slice Std.U32) («from» : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← Slice.index_usize v «from»
  let a1 ← Array.update a 0#usize i
  tags.adjoint_loop { start := 1#usize, «end» := 256#usize } v «from» a1

/-- [nunatak::tags::BLOCKS]
    Source: 'nunatak/src/tags.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.tags.BLOCKS : Result Std.Usize := do
  let i ← params.NONCE_LEN + params.COMMIT_LEN
  i / 256#usize

/-- [nunatak::tags::TAG_COLUMNS]
    Source: 'nunatak/src/tags.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.tags.TAG_COLUMNS : Result Std.Usize := params.NONCE_LEN + params.COMMIT_LEN

/-- [nunatak::tags::correlation]: loop body 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.correlation_loop0_loop0.body
  (piece : Array (Array Std.U32 256#usize) 11#usize) (b : Std.Usize)
  (a : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Array.index_usize a j
    let i2 ← lift (UScalar.cast .U64 i1)
    let a1 ← Array.index_usize piece b
    let i3 ← Array.index_usize a1 j
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← lift (core.num.U64.wrapping_mul i2 i4)
    let i6 ← lift (core.num.U64.wrapping_add i i5)
    let a2 ← Array.update sum j i6
    ok (cont (iter1, a2))

/-- [nunatak::tags::correlation]: loop 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.correlation_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (piece : Array (Array Std.U32 256#usize) 11#usize)
  (sum : Array Std.U64 256#usize) (b : Std.Usize) (a : Array Std.U32 256#usize)
  :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => tags.correlation_loop0_loop0.body piece b a iter1
      sum1)
    (iter, sum)

/-- [nunatak::tags::correlation]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.correlation_loop0.body
  (chi : tags.Chi) (r : Std.Usize)
  (piece : Array (Array Std.U32 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (Array Std.U64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let s := alloc.vec.Vec.deref chi.values
    let i ← tags.TAG_COLUMNS
    let i1 ← r * i
    let i2 ← 256#usize * b
    let i3 ← i1 + i2
    let a ← tags.adjoint s i3
    let a1 ← mldsa.ring.ntt a
    let sum1 ←
      tags.correlation_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        piece sum b a1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) a1
    ok (cont (iter1, sum1))

/-- [nunatak::tags::correlation]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.correlation_loop0
  (iter : core.ops.range.Range Std.Usize) (chi : tags.Chi) (r : Std.Usize)
  (piece : Array (Array Std.U32 256#usize) 11#usize)
  (sum : Array Std.U64 256#usize) :
  Result (Array Std.U64 256#usize)
  := do
  loop
    (fun (iter1, sum1) => tags.correlation_loop0.body chi r piece iter1 sum1)
    (iter, sum)

/-- [nunatak::tags::correlation]: loop body 2:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.correlation_loop1.body
  (sum : Array Std.U64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← mldsa.ring.reduce i
    let a ← Array.update out j i1
    ok (cont (iter1, a))

/-- [nunatak::tags::correlation]: loop 2:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.correlation_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 256#usize)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => tags.correlation_loop1.body sum iter1 out1)
    (iter, out)

/-- [nunatak::tags::correlation]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.correlation
  (chi : tags.Chi) (r : Std.Usize)
  (piece : Array (Array Std.U32 256#usize) 11#usize) :
  Result (Array Std.U32 256#usize)
  := do
  let sum := Array.repeat 256#usize 0#u64
  let i ← tags.BLOCKS
  let sum1 ←
    tags.correlation_loop0 { start := 0#usize, «end» := i } chi r piece sum
  let out := Array.repeat 256#usize 0#u32
  let out1 ←
    tags.correlation_loop1 { start := 0#usize, «end» := 256#usize } sum1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) sum1
  mldsa.ring.intt out1

/-- [nunatak::tags::transform]: loop body 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.transform_loop0_loop0.body
  (s : Slice Std.U32) (factor : Std.U32) (first : Std.Usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 11#usize)) (Array (Array Std.U32 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize s i1
    let i3 ← mldsa.ring.mul factor i2
    let i4 ← first + p
    let (a, index_mut_back) ← Array.index_mut_usize out i4
    let a1 ← Array.update a j i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak::tags::transform]: loop 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.transform_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (factor : Std.U32) (out : Array (Array Std.U32 256#usize) 11#usize)
  (first : Std.Usize) (p : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, out1) => tags.transform_loop0_loop0.body s factor first p
      iter1 out1)
    (iter, out)

/-- [nunatak::tags::transform]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.transform_loop0.body
  (s : Slice Std.U32) (factor : Std.U32) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 11#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 11#usize)) (Array (Array Std.U32 256#usize) 11#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let out1 ←
      tags.transform_loop0_loop0 { start := 0#usize, «end» := 256#usize } s
        factor out first p
    let i ← first + p
    let (a, index_mut_back) ← Array.index_mut_usize out1 i
    let a1 ← mldsa.ring.ntt a
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak::tags::transform]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.transform_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (factor : Std.U32) (out : Array (Array Std.U32 256#usize) 11#usize)
  (first : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 11#usize)
  := do
  loop
    (fun (iter1, out1) => tags.transform_loop0.body s factor first iter1 out1)
    (iter, out)

/-- [nunatak::tags::transform]:
    Source: 'nunatak/src/tags.rs' -/
@[reducible]
def _root_.nunatak.tags.transform
  (s : Slice Std.U32) (factor : Std.U32)
  (out : Array (Array Std.U32 256#usize) 11#usize) (first : Std.Usize)
  (count : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 11#usize)
  := do
  tags.transform_loop0 { start := 0#usize, «end» := count } s factor out first

/-- [nunatak::tags::KEY_TAGS]
    Source: 'nunatak/src/tags.rs' -/
@[global_simps, irreducible] def _root_.nunatak.tags.KEY_TAGS : Std.Usize := 256#usize

/-- [nunatak::tags::key_tags]: loop body 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.key_tags_loop0_loop0.body
  (masks : Slice (Array Std.U32 9#usize)) (r : Std.Usize)
  (p : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (tags1 : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags1)
  | some k =>
    let i ← 256#usize - k
    let i1 ← Array.index_usize p i
    let i2 ← lift (core.num.U32.wrapping_sub mldsa.ring.Q i1)
    let a ← Slice.index_usize masks k
    let i3 ← Array.index_usize a r
    let i4 ← mldsa.ring.add i2 i3
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 9#usize)) tags1 k
    let a2 ← Array.update a1 r i4
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [nunatak::tags::key_tags]: loop 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.key_tags_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (masks : Slice (Array Std.U32 9#usize))
  (tags1 : alloc.vec.Vec (Array Std.U32 9#usize)) (r : Std.Usize)
  (p : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, tags2) => tags.key_tags_loop0_loop0.body masks r p iter1
      tags2)
    (iter, tags1)

/-- [nunatak::tags::key_tags]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.key_tags_loop0.body
  (chi : tags.Chi) (masks : Slice (Array Std.U32 9#usize))
  (piece : Array (Array Std.U32 256#usize) 11#usize)
  (iter : core.ops.range.Range Std.Usize)
  (tags1 : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize))) (alloc.vec.Vec (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done tags1)
  | some r =>
    let p ← tags.correlation chi r piece
    let i ← Array.index_usize p 0#usize
    let a ← Slice.index_usize masks 0#usize
    let i1 ← Array.index_usize a r
    let i2 ← mldsa.ring.add i i1
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 9#usize)) tags1 0#usize
    let a2 ← Array.update a1 r i2
    let v := index_mut_back a2
    let tags2 ←
      tags.key_tags_loop0_loop0 { start := 1#usize, «end» := tags.KEY_TAGS }
        masks v r p
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) p
    ok (cont (iter1, tags2))

/-- [nunatak::tags::key_tags]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.key_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (chi : tags.Chi)
  (masks : Slice (Array Std.U32 9#usize))
  (piece : Array (Array Std.U32 256#usize) 11#usize)
  (tags1 : alloc.vec.Vec (Array Std.U32 9#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, tags2) => tags.key_tags_loop0.body chi masks piece iter1
      tags2)
    (iter, tags1)

/-- [nunatak::tags::key_tags]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.key_tags
  (chi : tags.Chi) (masks : Slice (Array Std.U32 9#usize)) (s1 : Slice Std.U32)
  (s2 : Slice Std.U32) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let piece := Array.repeat 11#usize a
  let i ← params.NONCE_LEN / 256#usize
  let piece1 ← tags.transform s1 8#u32 piece 0#usize i
  let i1 ← mldsa.ring.Q - 16#u32
  let i2 ← params.NONCE_LEN / 256#usize
  let i3 ← params.COMMIT_LEN / 256#usize
  let piece2 ← tags.transform s2 i1 piece1 i2 i3
  let a1 := Array.repeat 9#usize 0#u32
  let tags1 ←
    alloc.vec.from_elem (core.clone.CloneArray 9#usize core.clone.CloneU32) a1
      tags.KEY_TAGS
  let tags2 ←
    tags.key_tags_loop0 { start := 0#usize, «end» := params.TAG_ROWS } chi
      masks piece2 tags1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) piece2
  ok tags2

/-- [nunatak::tags::key_masks]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.key_masks
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec (Array Std.U32 9#usize))
  := do
  hash.key_masks key sid

/-- [nunatak::tags::{nunatak::tags::Chi}::of]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.Chi.of
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) :
  Result tags.Chi
  := do
  let v ← hash.chi key sid
  ok { values := v }

/-- [nunatak::tags::{impl core::ops::drop::Drop for nunatak::tags::Chi}::drop]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.Chi.Insts.CoreOpsDropDrop.drop
  (self : tags.Chi) : Result tags.Chi := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.values
  ok { values := v }

/-- [nunatak::tags::encode]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.encode_loop.body
  (t : Array Std.U32 9#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let i ← Array.index_usize t r
    let i1 ← lift (UScalar.cast .U8 i)
    let out1 ← alloc.vec.Vec.push out i1
    let i2 ← Array.index_usize t r
    let i3 ← i2 >>> 8#i32
    let i4 ← lift (UScalar.cast .U8 i3)
    let out2 ← alloc.vec.Vec.push out1 i4
    let i5 ← Array.index_usize t r
    let i6 ← i5 >>> 16#i32
    let i7 ← lift (UScalar.cast .U8 i6)
    let out3 ← alloc.vec.Vec.push out2 i7
    ok (cont (iter1, out3))

/-- [nunatak::tags::encode]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.encode_loop
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 9#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => tags.encode_loop.body t iter1 out1)
    (iter, out)

/-- [nunatak::tags::encode]:
    Source: 'nunatak/src/tags.rs' -/
@[reducible]
def _root_.nunatak.tags.encode
  (t : Array Std.U32 9#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  tags.encode_loop { start := 0#usize, «end» := params.TAG_ROWS } t out

/-- [nunatak::tags::field_from]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.field_from
  (bytes : Slice Std.U8) («from» : Std.Usize) : Result field.Gf256 := do
  let i ← «from» + tags.FIELD_BYTES
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes { start := «from», «end» := i }
  let o ← field.Gf256.Insts.NunatakFieldFieldU8.from_bytes s
  match o with
  | none => field.Gf256.Insts.NunatakFieldFieldU8.zero
  | some x => ok x

/-- [nunatak::tags::ETA_BLOCKS]
    Source: 'nunatak/src/tags.rs' -/
@[global_simps, irreducible] def _root_.nunatak.tags.ETA_BLOCKS : Std.Usize := 24#usize

/-- [nunatak::tags::eta_tag]: loop body 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.eta_tag_loop0_loop0.body
  (eta : Slice Std.U8) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (block : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done block)
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← first + i1
    let i3 ← Slice.index_usize eta i2
    let i4 ← lift (i3 &&& 15#u8)
    let i5 ← 2#usize * i
    let i6 ← first + i5
    let i7 ← i6 + 1#usize
    let i8 ← Slice.index_usize eta i7
    let i9 ← lift (i8 &&& 15#u8)
    let i10 ← i9 <<< 4#i32
    let i11 ← lift (i4 ||| i10)
    let a ← Array.update block i i11
    ok (cont (iter1, a))

/-- [nunatak::tags::eta_tag]: loop 1:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.eta_tag_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (eta : Slice Std.U8)
  (block : Array Std.U8 32#usize) (first : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, block1) => tags.eta_tag_loop0_loop0.body eta first iter1
      block1)
    (iter, block)

/-- [nunatak::tags::eta_tag]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.eta_tag_loop0.body
  (delta : field.Gf256) (eta : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (sum : field.Gf256)
  (block : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Gf256 × (Array
    Std.U8 32#usize)) (field.Gf256 × (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, block))
  | some b =>
    let i ← 2#usize * tags.FIELD_BYTES
    let i1 ← tags.ETA_BLOCKS - 1#usize
    let i2 ← i1 - b
    let first ← i * i2
    let block1 ←
      tags.eta_tag_loop0_loop0 { start := 0#usize, «end» := tags.FIELD_BYTES }
        eta block first
    let s ← lift (Array.to_slice block1)
    let g ← tags.field_from s 0#usize
    let g1 ← field.Gf256.Insts.NunatakFieldFieldU8.add sum g
    let sum1 ← field.Gf256.Insts.NunatakFieldFieldU8.mul g1 delta
    ok (cont (iter1, sum1, block1))

/-- [nunatak::tags::eta_tag]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.eta_tag_loop0
  (iter : core.ops.range.Range Std.Usize) (delta : field.Gf256)
  (eta : Slice Std.U8) (sum : field.Gf256) (block : Array Std.U8 32#usize) :
  Result (field.Gf256 × (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, sum1, block1) => tags.eta_tag_loop0.body delta eta iter1 sum1
      block1)
    (iter, sum, block)

/-- [nunatak::tags::eta_tag]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.eta_tag
  (delta : field.Gf256) (beta : field.Gf256) (eta : Slice Std.U8) :
  Result field.Gf256
  := do
  let sum ← field.Gf256.Insts.NunatakFieldFieldU8.zero
  let block := Array.repeat 32#usize 0#u8
  let (sum1, block1) ←
    tags.eta_tag_loop0 { start := 0#usize, «end» := tags.ETA_BLOCKS } delta eta
      sum block
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) block1
  field.Gf256.Insts.NunatakFieldFieldU8.add sum1 beta

/-- [nunatak::tags::field_bytes]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.field_bytes (x : field.Gf256) : Result (Array Std.U8 32#usize) := do
  let b := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let s1 ← field.Gf256.Insts.NunatakFieldFieldU8.to_bytes x s
  ok (to_slice_mut_back s1)

/-- [nunatak::tags::plus]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.plus_loop.body
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some r =>
    let i ← Array.index_usize a r
    let i1 ← Array.index_usize b r
    let i2 ← mldsa.ring.add i i1
    let a1 ← Array.update t r i2
    ok (cont (iter1, a1))

/-- [nunatak::tags::plus]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.plus_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 9#usize)
  (b : Array Std.U32 9#usize) (t : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, t1) => tags.plus_loop.body a b iter1 t1)
    (iter, t)

/-- [nunatak::tags::plus]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.plus
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  let t := Array.repeat 9#usize 0#u32
  tags.plus_loop { start := 0#usize, «end» := params.TAG_ROWS } a b t

/-- [nunatak::tags::tag_masks]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.tag_masks
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize) (t : Std.U32) :
  Result ((Array Std.U32 9#usize) × (Array Std.U32 9#usize))
  := do
  hash.tag_masks key sid t

/-- [nunatak::tags::dot]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.dot_loop.body
  (a : Slice Std.U32) («from» : Std.Usize) (x : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← «from» + i
    let i2 ← Slice.index_usize a i1
    let i3 ← lift (UScalar.cast .U64 i2)
    let i4 ← Slice.index_usize x i
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_mul i3 i5)
    let sum1 ← lift (core.num.U64.wrapping_add sum i6)
    let i7 ← i % 16#usize
    if i7 = 15#usize
    then
      let i8 ← mldsa.ring.reduce sum1
      let sum2 ← lift (UScalar.cast .U64 i8)
      ok (cont (iter1, sum2))
    else ok (cont (iter1, sum1))

/-- [nunatak::tags::dot]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.dot_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  («from» : Std.Usize) (x : Slice Std.U32) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => tags.dot_loop.body a «from» x iter1 sum1)
    (iter, sum)

/-- [nunatak::tags::dot]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.dot
  (a : Slice Std.U32) («from» : Std.Usize) (x : Slice Std.U32) (n : Std.Usize)
  :
  Result Std.U32
  := do
  let sum ← tags.dot_loop { start := 0#usize, «end» := n } a «from» x 0#u64
  mldsa.ring.reduce sum

/-- [nunatak::tags::{nunatak::tags::Chi}::apply]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.Chi.apply_loop.body
  (self : tags.Chi) (x : Slice Std.U32) (x2 : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some r =>
    let i ← tags.TAG_COLUMNS
    let row ← r * i
    let s := alloc.vec.Vec.deref self.values
    let i1 ← tags.dot s row x params.NONCE_LEN
    let s1 := alloc.vec.Vec.deref self.values
    let i2 ← row + params.NONCE_LEN
    let i3 ← tags.dot s1 i2 x2 params.COMMIT_LEN
    let i4 ← mldsa.ring.add i1 i3
    let a ← Array.update t r i4
    ok (cont (iter1, a))

/-- [nunatak::tags::{nunatak::tags::Chi}::apply]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.Chi.apply_loop
  (iter : core.ops.range.Range Std.Usize) (self : tags.Chi) (x : Slice Std.U32)
  (x2 : Slice Std.U32) (t : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, t1) => tags.Chi.apply_loop.body self x x2 iter1 t1)
    (iter, t)

/-- [nunatak::tags::{nunatak::tags::Chi}::apply]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.Chi.apply
  (self : tags.Chi) (x : Slice Std.U32) (x2 : Slice Std.U32) :
  Result (Array Std.U32 9#usize)
  := do
  let t := Array.repeat 9#usize 0#u32
  tags.Chi.apply_loop { start := 0#usize, «end» := params.TAG_ROWS } self x x2
    t

/-- [nunatak::tags::decode]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.decode_loop.body
  (bytes : Slice Std.U8) («from» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 9#usize)
  (below : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize) × Bool) ((Array Std.U32 9#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t, below))
  | some r =>
    let i ← 3#usize * r
    let «at» ← «from» + i
    let i1 ← Slice.index_usize bytes «at»
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← «at» + 1#usize
    let i4 ← Slice.index_usize bytes i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← i5 <<< 8#i32
    let i7 ← lift (i2 ||| i6)
    let i8 ← «at» + 2#usize
    let i9 ← Slice.index_usize bytes i8
    let i10 ← lift (UScalar.cast .U32 i9)
    let i11 ← i10 <<< 16#i32
    let i12 ← lift (i7 ||| i11)
    let t1 ← Array.update t r i12
    let i13 ← mldsa.ring.Q - 1#u32
    let i14 ← Array.index_usize t1 r
    let i15 ← lift (core.num.U32.wrapping_sub i13 i14)
    let i16 ← i15 >>> 31#i32
    let b ← ct.open core.core.marker.CopyBool (i16 = 0#u32)
    ok (cont (iter1, t1, below && b))

/-- [nunatak::tags::decode]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.decode_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  («from» : Std.Usize) (t : Array Std.U32 9#usize) (below : Bool) :
  Result ((Array Std.U32 9#usize) × Bool)
  := do
  loop
    (fun (iter1, t1, below1) => tags.decode_loop.body bytes «from» iter1 t1
      below1)
    (iter, t, below)

/-- [nunatak::tags::decode]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.decode
  (bytes : Slice Std.U8) («from» : Std.Usize) :
  Result (Option (Array Std.U32 9#usize))
  := do
  let t := Array.repeat 9#usize 0#u32
  let (t1, below) ←
    tags.decode_loop { start := 0#usize, «end» := params.TAG_ROWS } bytes
      «from» t true
  if below
  then ok (some t1)
  else ok none

/-- [nunatak::tags::eta_matches]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.eta_matches
  (delta : field.Gf256) (beta : field.Gf256) (eta : Slice Std.U8)
  (tag : field.Gf256) :
  Result Bool
  := do
  let g ← tags.eta_tag delta beta eta
  let g1 ← field.Gf256.Insts.NunatakFieldFieldU8.add g tag
  let b ← field.Gf256.Insts.NunatakFieldFieldU8.is_zero g1
  ct.open core.core.marker.CopyBool b

/-- [nunatak::tags::minus]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.minus_loop.body
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some r =>
    let i ← Array.index_usize a r
    let i1 ← Array.index_usize b r
    let i2 ← mldsa.ring.sub i i1
    let a1 ← Array.update t r i2
    ok (cont (iter1, a1))

/-- [nunatak::tags::minus]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.minus_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 9#usize)
  (b : Array Std.U32 9#usize) (t : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, t1) => tags.minus_loop.body a b iter1 t1)
    (iter, t)

/-- [nunatak::tags::minus]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.minus
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  let t := Array.repeat 9#usize 0#u32
  tags.minus_loop { start := 0#usize, «end» := params.TAG_ROWS } a b t

/-- [nunatak::tags::combine]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.combine_loop.body
  (c : Array Std.U32 256#usize) (tags1 : Slice (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    9#usize)) (Array Std.U32 9#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← Array.index_usize c k
    if i = 1#u32
    then
      let a ← Slice.index_usize tags1 k
      let sum1 ← tags.plus sum a
      ok (cont (iter1, sum1))
    else
      let i1 ← Array.index_usize c k
      let i2 ← mldsa.ring.Q - 1#u32
      if i1 = i2
      then
        let a ← Slice.index_usize tags1 k
        let sum1 ← tags.minus sum a
        ok (cont (iter1, sum1))
      else ok (cont (iter1, sum))

/-- [nunatak::tags::combine]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.combine_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (tags1 : Slice (Array Std.U32 9#usize)) (sum : Array Std.U32 9#usize) :
  Result (Array Std.U32 9#usize)
  := do
  loop
    (fun (iter1, sum1) => tags.combine_loop.body c tags1 iter1 sum1)
    (iter, sum)

/-- [nunatak::tags::combine]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.combine
  (c : Array Std.U32 256#usize) (tags1 : Slice (Array Std.U32 9#usize)) :
  Result (Array Std.U32 9#usize)
  := do
  let sum := Array.repeat 9#usize 0#u32
  tags.combine_loop { start := 0#usize, «end» := tags.KEY_TAGS } c tags1 sum

/-- [nunatak::tags::same]: loop body 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop_body]
def _root_.nunatak.tags.same_loop.body
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize)
  (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some r =>
    let i ← Array.index_usize a r
    let i1 ← Array.index_usize b r
    let i2 ← lift (i ^^^ i1)
    let d1 ← lift (d ||| i2)
    ok (cont (iter1, d1))

/-- [nunatak::tags::same]: loop 0:
    Source: 'nunatak/src/tags.rs' -/
@[rust_loop]
def _root_.nunatak.tags.same_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 9#usize)
  (b : Array Std.U32 9#usize) (d : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => tags.same_loop.body a b iter1 d1)
    (iter, d)

/-- [nunatak::tags::same]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.same
  (a : Array Std.U32 9#usize) (b : Array Std.U32 9#usize) : Result Bool := do
  let d ←
    tags.same_loop { start := 0#usize, «end» := params.TAG_ROWS } a b 0#u32
  ct.open core.core.marker.CopyBool (d = 0#u32)

/-- Trait implementation: [nunatak::tags::{impl core::ops::drop::Drop for nunatak::tags::Chi}]
    Source: 'nunatak/src/tags.rs' -/
@[reducible]
def _root_.nunatak.tags.Chi.Insts.CoreOpsDropDrop : core.ops.drop.Drop tags.Chi := {
  drop := tags.Chi.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::tags::{nunatak::tags::Chi}::from_values]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.Chi.from_values
  (values : alloc.vec.Vec Std.U32) : Result tags.Chi := do
  ok { values }

/-- [nunatak::tags::{nunatak::tags::Chi}::draw]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.Chi.draw
  (stream : mldsa.keccak.Stream) :
  Result (tags.Chi × mldsa.keccak.Stream)
  := do
  let i ← tags.TAG_COLUMNS
  let i1 ← params.TAG_ROWS * i
  let values ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut values)
  let (stream1, s1) ← hash.uniform stream s
  let values1 := deref_mut_back s1
  ok ({ values := values1 }, stream1)

/-- [nunatak::tags::draw_mask]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.draw_mask
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U32 9#usize) × mldsa.keccak.Stream)
  := do
  let t := Array.repeat 9#usize 0#u32
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut t)
  let (stream1, s1) ← hash.uniform stream s
  let t1 := to_slice_mut_back s1
  ok (t1, stream1)

/-- [nunatak::tags::field_mac]:
    Source: 'nunatak/src/tags.rs' -/
def _root_.nunatak.tags.field_mac
  (delta : field.Gf256) (beta : field.Gf256) (x : field.Gf256) :
  Result field.Gf256
  := do
  let g ← field.Gf256.Insts.NunatakFieldFieldU8.mul delta x
  field.Gf256.Insts.NunatakFieldFieldU8.add g beta

end nunatak
