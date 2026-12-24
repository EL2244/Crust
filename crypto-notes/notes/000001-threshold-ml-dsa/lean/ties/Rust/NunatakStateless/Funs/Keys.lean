-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Code
import Rust.NunatakStateless.Funs.CoreSrcArrayEquality
import Rust.NunatakStateless.Funs.Link
import Rust.NunatakStateless.Funs.Params
import Rust.NunatakStateless.Funs.Pieces
import Rust.NunatakStateless.Funs.Tags
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::keys::PIECE_LEN]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.PIECE_LEN : Result Std.Usize := params.NONCE_LEN + params.COMMIT_LEN

/-- [nunatak_stateless::keys::VALUE_BYTES]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.VALUE_BYTES : Std.Usize := 3#usize

/-- [nunatak_stateless::keys::LOW_BYTES]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.LOW_BYTES : Std.Usize := 2#usize

/-- [nunatak_stateless::keys::PK_AT]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.PK_AT : Result Std.Usize := do
  let i ← 1#usize + 64#usize
  let i1 ← 2#usize * params.PARTIES
  let i2 ← i1 * 32#usize
  let i3 ← i + i2
  i3 + 32#usize

/-- [nunatak_stateless::keys::T0_AT]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.T0_AT : Result Std.Usize := do let i ← keys.PK_AT
                                                                 i + params.PK_LEN

/-- [nunatak_stateless::keys::PIECES_AT]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.PIECES_AT : Result Std.Usize := do
  let i ← keys.LOW_BYTES * params.COMMIT_LEN
  let i1 ← keys.T0_AT
  i1 + i

/-- [nunatak_stateless::keys::TAGS_AT]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.TAGS_AT : Result Std.Usize := do
  let i ← params.PARTIES - 1#usize
  let i1 ← i * keys.VALUE_BYTES
  let i2 ← keys.PIECE_LEN
  let i3 ← i1 * i2
  let i4 ← keys.PIECES_AT
  i4 + i3

/-- [nunatak_stateless::keys::DRAWS_LEN]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.DRAWS_LEN : Result Std.Usize := do
  let i ← keys.PIECE_LEN
  let i1 ← keys.VALUE_BYTES * i
  let i2 ← i1 + 64#usize
  let i3 ← params.PARTIES * i2
  let i4 ← 6#usize * 32#usize
  i3 + i4

/-- [nunatak_stateless::keys::SET_BYTES]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.SET_BYTES : Result Std.Usize := do
  let i ← nunatak.tags.TAG_BYTES
  let i1 ← tags.LASTING
  i * i1

/-- [nunatak_stateless::keys::NAMES]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.NAMES : Result Std.Usize := params.PARTIES * link.NAME_BYTES

/-- [nunatak_stateless::keys::MARKS]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.MARKS : Std.Usize := 4#usize

/-- [nunatak_stateless::keys::TAIL]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.TAIL : Result Std.Usize := 4#usize + 64#usize

/-- [nunatak_stateless::keys::ENCODED_LEN]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.ENCODED_LEN : Result Std.Usize := do
  let i ← params.PARTIES - 1#usize
  let i1 ← keys.SET_BYTES
  let i2 ← i * i1
  let i3 ← keys.TAGS_AT
  let i4 ← i3 + i2
  let i5 ← keys.TAIL
  i4 + i5

/-- [nunatak_stateless::keys::LONGEST]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.LONGEST : Result Std.Usize := do
  let i ← params.PARTIES - 1#usize
  let i1 ← keys.SET_BYTES
  let i2 ← i * i1
  let i3 ← keys.ENCODED_LEN
  let i4 ← i3 + i2
  let i5 ← keys.NAMES
  let i6 ← i4 + i5
  i6 + keys.MARKS

/-- [nunatak_stateless::keys::NEITHER]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.NEITHER : Std.U8 := 0#u8

/-- [nunatak_stateless::keys::LOWER]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.LOWER : Std.U8 := 1#u8

/-- [nunatak_stateless::keys::HIGHER]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.HIGHER : Std.U8 := 2#u8

/-- [nunatak_stateless::keys::BOTH]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.BOTH : Std.U8 := 3#u8

/-- [nunatak_stateless::keys::SHARED]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.keys.SHARED : Std.U8 := 4#u8

/-- [nunatak_stateless::keys::WHOLE]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_stateless.keys.WHOLE : Array Std.U8 4#usize :=
  Array.make 4#usize [ 0#u8, keys.SHARED, keys.SHARED, keys.SHARED ]

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Keys}::drop]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.Insts.CoreOpsDropDrop.drop_loop0_loop0.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)) (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some g =>
    let (a1, index_mut_back) ← Array.index_mut_usize a j
    let (v, index_mut_back1) ← Array.index_mut_usize a1 g
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let a2 := index_mut_back1 v1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Keys}::drop]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.Insts.CoreOpsDropDrop.drop_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (j : Std.Usize) :
  Result (Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize)
  := do
  loop
    (fun (iter1, a1) => keys.Keys.Insts.CoreOpsDropDrop.drop_loop0_loop0.body j
      iter1 a1)
    (iter, a)

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Keys}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.Insts.CoreOpsDropDrop.drop_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 4#usize) × (Array (Array (alloc.vec.Vec (Array Std.U32 9#usize))
    4#usize) 4#usize)) ((Array (alloc.vec.Vec Std.U32) 4#usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some j =>
    let (v, index_mut_back) ← Array.index_mut_usize a j
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let a2 ←
      keys.Keys.Insts.CoreOpsDropDrop.drop_loop0_loop0
        { start := 0#usize, «end» := params.PARTIES } a1 j
    let a3 := index_mut_back v1
    ok (cont (iter1, a3, a2))

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Keys}::drop]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.Insts.CoreOpsDropDrop.drop_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  :
  Result ((Array (alloc.vec.Vec Std.U32) 4#usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize))
  := do
  loop
    (fun (iter1, a2, a3) => keys.Keys.Insts.CoreOpsDropDrop.drop_loop0.body
      iter1 a2 a3)
    (iter, a, a1)

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Keys}::drop]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Keys.Insts.CoreOpsDropDrop.drop
  (self : keys.Keys) : Result keys.Keys := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.seeds
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.pair
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.cookie
  let (a3, a4) ←
    keys.Keys.Insts.CoreOpsDropDrop.drop_loop0
      { start := 0#usize, «end» := params.PARTIES } self.pieces self.key_tags
  ok
    {
      self
        with
        seeds := a, pair := a1, cookie := a2, pieces := a3, key_tags := a4
    }

/-- Trait implementation: [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Keys}]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[reducible]
def _root_.nunatak_stateless.keys.Keys.Insts.CoreOpsDropDrop : core.ops.drop.Drop keys.Keys := {
  drop := keys.Keys.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::tr]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Keys.tr (self : keys.Keys) : Result (Array Std.U8 64#usize) := do
  ok self.public.tr

/-- [nunatak_stateless::keys::put_values]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.put_values_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := keys.VALUE_BYTES }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::put_values]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.put_values_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.put_values_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::put_values]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.put_values
  (v : Slice Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len v
  keys.put_values_loop { start := 0#usize, «end» := i } v out

/-- [nunatak_stateless::keys::stored_digest]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.stored_digest
  (rules : Std.U32) (bytes1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        115#u8, 116#u8, 111#u8, 114#u8, 101#u8, 100#u8, 45#u8, 107#u8, 101#u8,
        121#u8, 115#u8
        ]))
  oracle.view_at rules s bytes1

/-- [nunatak_stateless::keys::put_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.put_tags_loop.body
  (t : Slice (Array Std.U32 9#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize t i
    let out1 ← nunatak.tags.encode a out
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::put_tags]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.put_tags_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 9#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.put_tags_loop.body t iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::put_tags]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.put_tags
  (t : Slice (Array Std.U32 9#usize)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len t
  keys.put_tags_loop { start := 0#usize, «end» := i } t out

/-- [nunatak_stateless::keys::alike]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.alike_loop0_loop0.body
  (a : Slice (Array Std.U32 9#usize)) (b : Slice (Array Std.U32 9#usize))
  (k : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some r =>
    let a1 ← Slice.index_usize a k
    let i ← Array.index_usize a1 r
    let a2 ← Slice.index_usize b k
    let i1 ← Array.index_usize a2 r
    let i2 ← lift (i ^^^ i1)
    let d1 ← lift (d ||| i2)
    ok (cont (iter1, d1))

/-- [nunatak_stateless::keys::alike]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.alike_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 9#usize))
  (b : Slice (Array Std.U32 9#usize)) (d : Std.U32) (k : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => keys.alike_loop0_loop0.body a b k iter1 d1)
    (iter, d)

/-- [nunatak_stateless::keys::alike]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.alike_loop0.body
  (a : Slice (Array Std.U32 9#usize)) (b : Slice (Array Std.U32 9#usize))
  (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some k =>
    let d1 ←
      keys.alike_loop0_loop0
        { start := 0#usize, «end» := nunatak.params.TAG_ROWS } a b d k
    ok (cont (iter1, d1))

/-- [nunatak_stateless::keys::alike]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.alike_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 9#usize))
  (b : Slice (Array Std.U32 9#usize)) (d : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => keys.alike_loop0.body a b iter1 d1)
    (iter, d)

/-- [nunatak_stateless::keys::alike]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.alike
  (a : Slice (Array Std.U32 9#usize)) (b : Slice (Array Std.U32 9#usize)) :
  Result Bool
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  if i != i1
  then ok false
  else
    let i2 := Slice.len a
    let d ← keys.alike_loop0 { start := 0#usize, «end» := i2 } a b 0#u32
    let i3 ← lift (core.num.U32.wrapping_sub 0#u32 d)
    let i4 ← lift (d ||| i3)
    let i5 ← i4 >>> 31#i32
    let i6 ← ct.open core.marker.CopyU32 i5
    ok (i6 = 0#u32)

/-- [nunatak_stateless::keys::form_of]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.form_of
  (lower : Slice (Array Std.U32 9#usize))
  (higher : Slice (Array Std.U32 9#usize)) :
  Result Std.U8
  := do
  let b ← core.slice.Slice.is_empty lower
  if b
  then
    let b1 ← core.slice.Slice.is_empty higher
    if b1
    then ok keys.NEITHER
    else ok keys.HIGHER
  else
    let b1 ← core.slice.Slice.is_empty higher
    if b1
    then ok keys.LOWER
    else
      let b2 ← keys.alike lower higher
      if b2
      then ok keys.SHARED
      else ok keys.BOTH

/-- [nunatak_stateless::keys::givers]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.givers_loop.body
  (p : Std.Usize) (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.Usize 2#usize) (n : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize) × Std.Usize) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    if g != p
    then
      if g != w
      then
        if n < 2#usize
        then
          let a ← Array.update out n g
          let n1 ← n + 1#usize
          ok (cont (iter1, a, n1))
        else ok (cont (iter1, out, n))
      else ok (cont (iter1, out, n))
    else ok (cont (iter1, out, n))

/-- [nunatak_stateless::keys::givers]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.givers_loop
  (iter : core.ops.range.Range Std.Usize) (p : Std.Usize) (w : Std.Usize)
  (out : Array Std.Usize 2#usize) (n : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, out1, n1) => keys.givers_loop.body p w iter1 out1 n1)
    (iter, out, n)

/-- [nunatak_stateless::keys::givers]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.givers
  (p : Std.Usize) (w : Std.Usize) : Result (Array Std.Usize 2#usize) := do
  let out := Array.repeat 2#usize 0#usize
  keys.givers_loop { start := 0#usize, «end» := params.PARTIES } p w out
    0#usize

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::put_key_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.put_key_tags_loop0.body
  (self : keys.Keys) (a : Array Bool 4#usize)
  (a1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (marks : Array Std.U8 4#usize) (next : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array Std.U8 4#usize) × Std.Usize) ((alloc.vec.Vec Std.U8) ×
    (Array Std.U8 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, marks))
  | some w =>
    let b ← Array.index_usize a w
    let i ← lift (UScalar.cast_fromBool .U8 b)
    let i1 ← i <<< w
    let i2 ← Array.index_usize marks 0#usize
    let i3 ← lift (i2 ||| i1)
    let (_, index_mut_back) ← Array.index_mut_usize marks 0#usize
    if w != self.me
    then
      let g ← keys.givers self.me w
      let i4 ← Array.index_usize g 0#usize
      let a2 ← Array.index_usize a1 w
      let v ← Array.index_usize a2 i4
      let s := alloc.vec.Vec.deref v
      let i5 ← Array.index_usize g 1#usize
      let a3 ← Array.index_usize a1 w
      let v1 ← Array.index_usize a3 i5
      let s1 := alloc.vec.Vec.deref v1
      let i6 ← keys.form_of s s1
      let marks1 := index_mut_back i3
      let marks2 ← Array.update marks1 next i6
      let i7 ← Array.index_usize g 0#usize
      let a4 ← Array.index_usize a1 w
      let v2 ← Array.index_usize a4 i7
      let s2 := alloc.vec.Vec.deref v2
      let out1 ← keys.put_tags s2 out
      let i8 ← Array.index_usize marks2 next
      let out2 ←
        if i8 != keys.SHARED
        then
          do
          let i9 ← Array.index_usize g 1#usize
          let a5 ← Array.index_usize a1 w
          let v3 ← Array.index_usize a5 i9
          let s3 := alloc.vec.Vec.deref v3
          keys.put_tags s3 out1
        else ok out1
      let next1 ← next + 1#usize
      ok (cont (iter1, out2, marks2, next1))
    else let a2 := index_mut_back i3
         ok (cont (iter1, out, a2, next))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::put_key_tags]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.put_key_tags_loop0
  (self : keys.Keys) (iter : core.ops.range.Range Std.Usize)
  (a : Array Bool 4#usize)
  (a1 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (out : alloc.vec.Vec Std.U8) (marks : Array Std.U8 4#usize)
  (next : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U8 4#usize))
  := do
  loop
    (fun (iter1, out1, marks1, next1) => keys.Keys.put_key_tags_loop0.body self
      a a1 iter1 out1 marks1 next1)
    (iter, out, marks, next)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::put_key_tags]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.put_key_tags_loop1.body
  (a : Array (Array Std.U8 64#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a1 ← Array.index_usize a l
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::put_key_tags]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.put_key_tags_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 64#usize) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.Keys.put_key_tags_loop1.body a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::put_key_tags]: loop body 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.put_key_tags_loop2.body
  (a : Array (Array Std.U8 64#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a1 ← Array.index_usize a l
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::put_key_tags]: loop 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.put_key_tags_loop2
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 64#usize) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.Keys.put_key_tags_loop2.body a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::put_key_tags]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Keys.put_key_tags
  (self : keys.Keys) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let marks := Array.repeat 4#usize 0#u8
  let (out1, marks1) ←
    keys.Keys.put_key_tags_loop0 self
      { start := 0#usize, «end» := params.PARTIES } self.lacks self.key_tags
      out marks 1#usize
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 marks1
      keys.WHOLE
  if b
  then
    let out2 ←
      keys.Keys.put_key_tags_loop1
        { start := 0#usize, «end» := params.PARTIES } self.names out1
    let s ← lift (Array.to_slice marks1)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
  else
    let a := Array.repeat 4#usize link.UNNAMED
    let b1 ←
      core.array.equality.PartialEqArray.ne (Array.Insts.CoreCmpPartialEqArray
        64#usize core.cmp.PartialEqU8) self.names a
    if b1
    then
      let out2 ←
        keys.Keys.put_key_tags_loop2
          { start := 0#usize, «end» := params.PARTIES } self.names out1
      let s ← lift (Array.to_slice marks1)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s
    else ok out1

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.encode_loop0.body
  (a : Array (Array Std.U8 32#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a1 ← Array.index_usize a j
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.encode_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.Keys.encode_loop0.body a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.encode_loop1.body
  (a : Array (Array Std.U8 32#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a1 ← Array.index_usize a j
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.encode_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.Keys.encode_loop1.body a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop body 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.encode_loop2.body
  (v : alloc.vec.Vec Std.I32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v i
    let i2 ← 4096#i32 - i1
    let i3 ← lift (IScalar.hcast .U16 i2)
    let a ← lift (core.num.U16.to_le_bytes i3)
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.encode_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.I32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.Keys.encode_loop2.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop body 3:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.encode_loop3.body
  (i : Std.Usize) (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    if j != i
    then
      let v ← Array.index_usize a j
      let s := alloc.vec.Vec.deref v
      let out1 ← keys.put_values s out
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]: loop 3:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.encode_loop3
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.Keys.encode_loop3.body i a iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::encode]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Keys.encode
  (self : keys.Keys) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← keys.LONGEST
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← lift (UScalar.cast .U8 self.me)
  let out1 ← alloc.vec.Vec.push out i1
  let s ← lift (Array.to_slice self.kd)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let out3 ←
    keys.Keys.encode_loop0 { start := 0#usize, «end» := params.PARTIES }
      self.seeds out2
  let out4 ←
    keys.Keys.encode_loop1 { start := 0#usize, «end» := params.PARTIES }
      self.pair out3
  let s1 ← lift (Array.to_slice self.cookie)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s1
  let s2 := alloc.vec.Vec.deref self.pk
  let out6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s2
  let out7 ←
    keys.Keys.encode_loop2 { start := 0#usize, «end» := params.COMMIT_LEN }
      self.t0 out6
  let out8 ←
    keys.Keys.encode_loop3 { start := 0#usize, «end» := params.PARTIES }
      self.me self.pieces out7
  let out9 ← keys.Keys.put_key_tags self out8
  let a ← lift (core.num.U32.to_le_bytes self.rules)
  let s3 ← lift (Array.to_slice a)
  let out10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out9 s3
  let s4 := alloc.vec.Vec.deref out10
  let digest ← keys.stored_digest self.rules s4
  let s5 ← lift (Array.to_slice digest)
  let out11 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out10 s5
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out11

/-- [nunatak_stateless::keys::below]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.below (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub a b)
  i >>> 31#i32

/-- [nunatak_stateless::keys::t1_at]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.t1_at (pk : Slice Std.U8) (i : Std.Usize) : Result Std.U32 := do
  let bit ← 10#usize * i
  let i1 ← bit / 8#usize
  let «at» ← 32#usize + i1
  let i2 ← Slice.index_usize pk «at»
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← «at» + 1#usize
  let i5 ← Slice.index_usize pk i4
  let i6 ← lift (UScalar.cast .U32 i5)
  let i7 ← i6 <<< 8#i32
  let pair ← lift (i3 ||| i7)
  let i8 ← bit % 8#usize
  let i9 ← pair >>> i8
  ok (i9 &&& 1023#u32)

/-- [nunatak_stateless::keys::t_outside]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.t_outside_loop.body
  (pk : Slice Std.U8) (t0 : Slice Std.I32)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← keys.t1_at pk i
    let i2 ← i1 <<< 13#i32
    let i3 ← Slice.index_usize t0 i
    let i4 ← lift (core.num.I32.wrapping_add i3 4096#i32)
    let i5 ← lift (IScalar.hcast .U32 i4)
    let shifted ← lift (core.num.U32.wrapping_add i2 i5)
    let i6 ← keys.below shifted 4096#u32
    let i7 ← mldsa.ring.Q + 4096#u32
    let i8 ← keys.below shifted i7
    let i9 ← lift (1#u32 ^^^ i8)
    let i10 ← lift (i6 ||| i9)
    let out1 ← lift (out ||| i10)
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::t_outside]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.t_outside_loop
  (iter : core.ops.range.Range Std.Usize) (pk : Slice Std.U8)
  (t0 : Slice Std.I32) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => keys.t_outside_loop.body pk t0 iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::t_outside]:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[reducible]
def _root_.nunatak_stateless.keys.t_outside
  (pk : Slice Std.U8) (t0 : Slice Std.I32) : Result Std.U32 := do
  keys.t_outside_loop { start := 0#usize, «end» := params.COMMIT_LEN } pk t0
    0#u32

/-- [nunatak_stateless::keys::read_low]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.read_low_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (t0 : alloc.vec.Vec Std.I32) (outside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32) × Std.U32) ((alloc.vec.Vec Std.I32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (t0, outside))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← keys.T0_AT
    let i3 ← i2 + i1
    let i4 ← Slice.index_usize bytes1 i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← 2#usize * i
    let i7 ← keys.T0_AT
    let i8 ← i7 + i6
    let i9 ← i8 + 1#usize
    let i10 ← Slice.index_usize bytes1 i9
    let i11 ← lift (UScalar.cast .U32 i10)
    let i12 ← i11 <<< 8#i32
    let i13 ← lift (i5 ||| i12)
    let v ← ct.open core.marker.CopyU32 i13
    let i14 ← keys.below v 8192#u32
    let i15 ← lift (1#u32 ^^^ i14)
    let outside1 ← lift (outside ||| i15)
    let i16 ← lift (core.num.U32.wrapping_sub 4096#u32 v)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        t0 i
    let i17 ← lift (UScalar.hcast .I32 i16)
    let t01 := index_mut_back i17
    ok (cont (iter1, t01, outside1))

/-- [nunatak_stateless::keys::read_low]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.read_low_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (t0 : alloc.vec.Vec Std.I32) (outside : Std.U32) :
  Result ((alloc.vec.Vec Std.I32) × Std.U32)
  := do
  loop
    (fun (iter1, t01, outside1) => keys.read_low_loop.body bytes1 iter1 t01
      outside1)
    (iter, t0, outside)

/-- [nunatak_stateless::keys::read_low]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.read_low
  (bytes1 : Slice Std.U8) : Result ((alloc.vec.Vec Std.I32) × Std.U32) := do
  let t0 ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.COMMIT_LEN
  keys.read_low_loop { start := 0#usize, «end» := params.COMMIT_LEN } bytes1 t0
    0#u32

/-- [nunatak_stateless::keys::sets_in]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.sets_in (form : Std.U8) : Result Std.Usize := do
  if form = keys.NEITHER
  then ok 0#usize
  else if form = keys.BOTH
       then ok 2#usize
       else ok 1#usize

/-- [nunatak_stateless::keys::marks_fit]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.marks_fit_loop.body
  (marks : Array Std.U8 4#usize) (iter : core.ops.range.Range Std.Usize)
  (fit : Bool) (sets : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Std.Usize)
    (Bool × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (fit, sets))
  | some k =>
    let fit1 : Bool ←
      if fit
      then do
           let i ← Array.index_usize marks k
           ok (i <= keys.SHARED)
      else ok false
    let i ← Array.index_usize marks k
    let i1 ← keys.sets_in i
    let sets1 ← sets + i1
    ok (cont (iter1, fit1, sets1))

/-- [nunatak_stateless::keys::marks_fit]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.marks_fit_loop
  (iter : core.ops.range.Range Std.Usize) (marks : Array Std.U8 4#usize)
  (fit : Bool) (sets : Std.Usize) :
  Result (Bool × Std.Usize)
  := do
  loop
    (fun (iter1, fit1, sets1) => keys.marks_fit_loop.body marks iter1 fit1
      sets1)
    (iter, fit, sets)

/-- [nunatak_stateless::keys::marks_fit]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.marks_fit
  (me : Std.Usize) (marks : Array Std.U8 4#usize) (len : Std.Usize) :
  Result Bool
  := do
  let i ← Array.index_usize marks 0#usize
  let fit : Bool ←
    if i < 16#u8
    then
      do
      let i1 ← Array.index_usize marks 0#usize
      let i2 ← i1 >>> me
      let i3 ← lift (i2 &&& 1#u8)
      ok (i3 = 0#u8)
    else ok false
  let (fit1, sets) ←
    keys.marks_fit_loop { start := 1#usize, «end» := keys.MARKS } marks fit
      0#usize
  if fit1
  then
    let i1 ← keys.ENCODED_LEN
    if len = i1
    then ok true
    else
      let i2 ← keys.SET_BYTES
      let i3 ← i2 * sets
      let i4 ← keys.TAGS_AT
      let i5 ← i4 + i3
      let i6 ← keys.NAMES
      let i7 ← i5 + i6
      let i8 ← i7 + keys.MARKS
      let i9 ← keys.TAIL
      let i10 ← i8 + i9
      ok (len = i10)
  else ok false

/-- [nunatak_stateless::keys::read_names]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.read_names_loop.body
  (bytes1 : Slice Std.U8) (me : Std.Usize) (flags : Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (names : Array (Array Std.U8 64#usize) 4#usize) (fit : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    64#usize) 4#usize) × Bool) ((Array (Array Std.U8 64#usize) 4#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, fit))
  | some l =>
    let (a, index_mut_back) ← Array.index_mut_usize names l
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ← link.NAME_BYTES * l
    let i1 ← «at» + i
    let i2 ← l + 1#usize
    let i3 ← link.NAME_BYTES * i2
    let i4 ← «at» + i3
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes1 { start := i1, «end» := i4 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let names1 := index_mut_back a1
    let a2 ← Array.index_usize names1 l
    let s3 ← lift (Array.to_slice a2)
    ct.open_slice core.marker.CopyU8 s3
    let held : Bool ←
      if l != me
      then do
           let i5 ← flags >>> l
           let i6 ← lift (i5 &&& 1#u8)
           ok (i6 = 0#u8)
      else ok false
    if fit
    then
      let a3 ← Array.index_usize names1 l
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a3
          link.UNNAMED
      ok (cont (iter1, names1, held = b))
    else ok (cont (iter1, names1, false))

/-- [nunatak_stateless::keys::read_names]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.read_names_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (me : Std.Usize) (flags : Std.U8)
  (names : Array (Array Std.U8 64#usize) 4#usize) («at» : Std.Usize)
  (fit : Bool) :
  Result ((Array (Array Std.U8 64#usize) 4#usize) × Bool)
  := do
  loop
    (fun (iter1, names1, fit1) => keys.read_names_loop.body bytes1 me flags
      «at» iter1 names1 fit1)
    (iter, names, fit)

/-- [nunatak_stateless::keys::read_names]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.read_names
  (bytes1 : Slice Std.U8) (me : Std.Usize) (flags : Std.U8) :
  Result ((Array (Array Std.U8 64#usize) 4#usize) × Bool)
  := do
  let names := Array.repeat 4#usize link.UNNAMED
  let i := Slice.len bytes1
  let i1 ← keys.ENCODED_LEN
  if i = i1
  then ok (names, true)
  else
    let i2 := Slice.len bytes1
    let i3 ← keys.TAIL
    let i4 ← i2 - i3
    let i5 ← i4 - keys.MARKS
    let i6 ← keys.NAMES
    let «at» ← i5 - i6
    keys.read_names_loop { start := 0#usize, «end» := params.PARTIES } bytes1
      me flags names «at» true

/-- [nunatak_stateless::keys::read_marks]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.read_marks
  (bytes1 : Slice Std.U8) : Result (Array Std.U8 4#usize) := do
  let i := Slice.len bytes1
  let i1 ← keys.ENCODED_LEN
  if i = i1
  then ok keys.WHOLE
  else
    let i2 := Slice.len bytes1
    let i3 ← keys.TAIL
    let i4 ← i2 - i3
    let «at» ← i4 - keys.MARKS
    let marks := Array.repeat 4#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut marks)
    let i5 ← «at» + keys.MARKS
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes1 { start := «at», «end» := i5 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let marks1 := to_slice_mut_back s2
    let s3 ← lift (Array.to_slice marks1)
    ct.open_slice core.marker.CopyU8 s3
    ok marks1

/-- [nunatak_stateless::keys::no_sets]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.no_sets
  : Result (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) := do
  ok
    (Array.make 4#usize [
      alloc.vec.Vec.new (Array Std.U32 9#usize), alloc.vec.Vec.new (Array
      Std.U32 9#usize), alloc.vec.Vec.new (Array Std.U32 9#usize),
      alloc.vec.Vec.new (Array Std.U32 9#usize)
      ])

/-- [nunatak_stateless::keys::no_key_tags]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.no_key_tags
  :
  Result (Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize)
  := do
  let a ← keys.no_sets
  let a1 ← keys.no_sets
  let a2 ← keys.no_sets
  let a3 ← keys.no_sets
  ok (Array.make 4#usize [ a, a1, a2, a3 ])

/-- [nunatak_stateless::keys::value_at]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.value_at
  (bytes1 : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i ← Slice.index_usize bytes1 «at»
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← «at» + 1#usize
  let i3 ← Slice.index_usize bytes1 i2
  let i4 ← lift (UScalar.cast .U32 i3)
  let i5 ← i4 <<< 8#i32
  let i6 ← lift (i1 ||| i5)
  let i7 ← «at» + 2#usize
  let i8 ← Slice.index_usize bytes1 i7
  let i9 ← lift (UScalar.cast .U32 i8)
  let i10 ← i9 <<< 16#i32
  ok (i6 ||| i10)

/-- [nunatak_stateless::keys::read_tags]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.read_tags_loop0_loop0.body
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32)
  (t : Array Std.U32 9#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × (Array
    Std.U32 9#usize)) (Std.U32 × (Array Std.U32 9#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, t))
  | some r =>
    let i ← nunatak.tags.TAG_BYTES
    let i1 ← i * k
    let i2 ← «at» + i1
    let i3 ← keys.VALUE_BYTES * r
    let i4 ← i2 + i3
    let i5 ← keys.value_at bytes1 i4
    let t1 ← Array.update t r i5
    let i6 ← Array.index_usize t1 r
    let i7 ← keys.below i6 mldsa.ring.Q
    let i8 ← lift (1#u32 ^^^ i7)
    let out1 ← lift (out ||| i8)
    ok (cont (iter1, out1, t1))

/-- [nunatak_stateless::keys::read_tags]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.read_tags_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (out : Std.U32) (k : Std.Usize)
  (t : Array Std.U32 9#usize) :
  Result (Std.U32 × (Array Std.U32 9#usize))
  := do
  loop
    (fun (iter1, out1, t1) => keys.read_tags_loop0_loop0.body bytes1 «at» k
      iter1 out1 t1)
    (iter, out, t)

/-- [nunatak_stateless::keys::read_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.read_tags_loop0.body
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (tags1 : alloc.vec.Vec (Array Std.U32 9#usize)) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 9#usize)) × Std.U32) ((alloc.vec.Vec (Array Std.U32 9#usize)) ×
    Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (tags1, out))
  | some k =>
    let t := Array.repeat 9#usize 0#u32
    let (out1, t1) ←
      keys.read_tags_loop0_loop0
        { start := 0#usize, «end» := nunatak.params.TAG_ROWS } bytes1 «at» out
        k t
    let tags2 ← alloc.vec.Vec.push tags1 t1
    ok (cont (iter1, tags2, out1))

/-- [nunatak_stateless::keys::read_tags]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.read_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (tags1 : alloc.vec.Vec (Array Std.U32 9#usize))
  (out : Std.U32) :
  Result ((alloc.vec.Vec (Array Std.U32 9#usize)) × Std.U32)
  := do
  loop
    (fun (iter1, tags2, out1) => keys.read_tags_loop0.body bytes1 «at» iter1
      tags2 out1)
    (iter, tags1, out)

/-- [nunatak_stateless::keys::read_tags]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.read_tags
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 9#usize)) × Std.U32)
  := do
  let i ← tags.LASTING
  let tags1 := alloc.vec.Vec.with_capacity (Array Std.U32 9#usize) i
  let i1 ← tags.LASTING
  keys.read_tags_loop0 { start := 0#usize, «end» := i1 } bytes1 «at» tags1
    0#u32

/-- [nunatak_stateless::keys::read_sets]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.read_sets
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (form : Std.U8) :
  Result ((alloc.vec.Vec (Array Std.U32 9#usize)) × (alloc.vec.Vec (Array
    Std.U32 9#usize)) × Std.U32)
  := do
  if form = keys.NEITHER
  then
    ok (alloc.vec.Vec.new (Array Std.U32 9#usize), alloc.vec.Vec.new (Array
      Std.U32 9#usize), 0#u32)
  else
    let (first, bad) ← keys.read_tags bytes1 «at»
    if form = keys.LOWER
    then ok (first, alloc.vec.Vec.new (Array Std.U32 9#usize), bad)
    else
      if form = keys.HIGHER
      then ok (alloc.vec.Vec.new (Array Std.U32 9#usize), first, bad)
      else
        if form = keys.SHARED
        then
          let v ←
            alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
              core.clone.CloneU32) first
          ok (v, first, bad)
        else
          let i ← keys.SET_BYTES
          let i1 ← «at» + i
          let (second, out) ← keys.read_tags bytes1 i1
          let i2 ← lift (bad ||| out)
          ok (first, second, i2)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_key_tags]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.read_key_tags_loop.body
  (me : Std.Usize) (bytes1 : Slice Std.U8) (marks : Array Std.U8 4#usize)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  («at» : Std.Usize) (next : Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize) × Std.Usize ×
    Std.Usize × Std.U32) ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize))
    4#usize) 4#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, bad))
  | some w =>
    if w != me
    then
      let g ← keys.givers me w
      let i ← Array.index_usize marks next
      let (lower, higher, out) ← keys.read_sets bytes1 «at» i
      let i1 ← Array.index_usize g 0#usize
      let _ ← Array.index_usize a w
      massert (i1 < 4#usize)
      let (a1, index_mut_back) ← Array.index_mut_usize a w
      let (v, index_mut_back1) ← Array.index_mut_usize a1 i1
      let a2 := index_mut_back1 v
      let a3 := index_mut_back a2
      let (a4, index_mut_back2) ← Array.index_mut_usize a3 w
      let a5 ← Array.update a4 i1 lower
      let i2 ← Array.index_usize g 1#usize
      let a6 := index_mut_back2 a5
      let _ ← Array.index_usize a6 w
      massert (i2 < 4#usize)
      let (a7, index_mut_back3) ← Array.index_mut_usize a6 w
      let (v1, index_mut_back4) ← Array.index_mut_usize a7 i2
      let a8 := index_mut_back4 v1
      let a9 := index_mut_back3 a8
      let (a10, index_mut_back5) ← Array.index_mut_usize a9 w
      let a11 ← Array.update a10 i2 higher
      let bad1 ← lift (bad ||| out)
      let i3 ← Array.index_usize marks next
      let i4 ← keys.sets_in i3
      let i5 ← keys.SET_BYTES
      let i6 ← i5 * i4
      let at1 ← «at» + i6
      let next1 ← next + 1#usize
      let a12 := index_mut_back5 a11
      ok (cont (iter1, a12, at1, next1, bad1))
    else ok (cont (iter1, a, «at», next, bad))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_key_tags]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.read_key_tags_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  (bytes1 : Slice Std.U8) (marks : Array Std.U8 4#usize) («at» : Std.Usize)
  (next : Std.Usize) (bad : Std.U32) :
  Result ((Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize) × Std.U32)
  := do
  loop
    (fun (iter1, a1, at1, next1, bad1) => keys.Keys.read_key_tags_loop.body me
      bytes1 marks iter1 a1 at1 next1 bad1)
    (iter, a, «at», next, bad)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_key_tags]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Keys.read_key_tags
  (self : keys.Keys) (bytes1 : Slice Std.U8) (marks : Array Std.U8 4#usize) :
  Result (Std.U32 × keys.Keys)
  := do
  let «at» ← keys.TAGS_AT
  let (a, bad) ←
    keys.Keys.read_key_tags_loop { start := 0#usize, «end» := params.PARTIES }
      self.me self.key_tags bytes1 marks «at» 1#usize 0#u32
  ok (bad, { self with key_tags := a })

/-- [nunatak_stateless::keys::nonzero]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.nonzero_loop.body
  (key : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let i1 ← Array.index_usize key i
    let i2 ← lift (UScalar.cast .U32 i1)
    let any1 ← lift (any ||| i2)
    ok (cont (iter1, any1))

/-- [nunatak_stateless::keys::nonzero]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.nonzero_loop
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 32#usize)
  (any : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => keys.nonzero_loop.body key iter1 any1)
    (iter, any)

/-- [nunatak_stateless::keys::nonzero]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.nonzero (key : Array Std.U8 32#usize) : Result Std.U32 := do
  let any ← keys.nonzero_loop { start := 0#usize, «end» := 32#usize } key 0#u32
  let i ← lift (core.num.U32.wrapping_sub 0#u32 any)
  i >>> 31#i32

/-- [nunatak_stateless::keys::read_values]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.read_values_loop.body
  (bytes1 : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out))
  | some i =>
    let i1 ← keys.VALUE_BYTES * i
    let i2 ← «at» + i1
    let x ← keys.value_at bytes1 i2
    let i3 ← keys.below x mldsa.ring.Q
    let i4 ← lift (1#u32 ^^^ i3)
    let out1 ← lift (out ||| i4)
    let v1 ← alloc.vec.Vec.push v x
    ok (cont (iter1, v1, out1))

/-- [nunatak_stateless::keys::read_values]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.read_values_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  («at» : Std.Usize) (v : alloc.vec.Vec Std.U32) (out : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, v1, out1) => keys.read_values_loop.body bytes1 «at» iter1 v1
      out1)
    (iter, v, out)

/-- [nunatak_stateless::keys::read_values]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.read_values
  (bytes1 : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  let v := alloc.vec.Vec.with_capacity Std.U32 count
  keys.read_values_loop { start := 0#usize, «end» := count } bytes1 «at» v
    0#u32

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_secrets]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.read_secrets_loop0.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U8
    32#usize) 4#usize) × (Array (Array Std.U8 32#usize) 4#usize)) ((Array
    (Array Std.U8 32#usize) 4#usize) × (Array (Array Std.U8 32#usize)
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1))
  | some j =>
    let (a2, index_mut_back) ← Array.index_mut_usize a j
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a2)
    let i ← 32#usize * j
    let i1 ← 65#usize + i
    let i2 ← 32#usize * j
    let i3 ← 97#usize + i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes1 { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let (a3, index_mut_back1) ← Array.index_mut_usize a1 j
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a3)
    let i4 ← 32#usize * j
    let i5 ← 193#usize + i4
    let i6 ← 32#usize * j
    let i7 ← 225#usize + i6
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes1 { start := i5, «end» := i7 }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let a4 := to_slice_mut_back1 s5
    let a5 := to_slice_mut_back s2
    let a6 := index_mut_back1 a4
    let a7 := index_mut_back a5
    ok (cont (iter1, a7, a6))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_secrets]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.read_secrets_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize) (bytes1 : Slice Std.U8) :
  Result ((Array (Array Std.U8 32#usize) 4#usize) × (Array (Array Std.U8
    32#usize) 4#usize))
  := do
  loop
    (fun (iter1, a2, a3) => keys.Keys.read_secrets_loop0.body bytes1 iter1 a2
      a3)
    (iter, a, a1)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_secrets]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.read_secrets_loop1.body
  (me : Std.Usize) (a : Array (Array Std.U8 32#usize) 4#usize)
  (marks : Array Std.U8 4#usize) (iter : core.ops.range.Range Std.Usize)
  (a1 : Array Bool 4#usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Bool 4#usize)
    × Std.U32) ((Array Bool 4#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a1, bad))
  | some l =>
    let i ← Array.index_usize marks 0#usize
    let i1 ← i >>> l
    let i2 ← lift (i1 &&& 1#u8)
    let (_, index_mut_back) ← Array.index_mut_usize a1 l
    if l != me
    then
      let a2 := index_mut_back (i2 = 1#u8)
      let b ← Array.index_usize a2 l
      let a3 ← Array.index_usize a l
      let i3 ← keys.nonzero a3
      let i4 ← lift (UScalar.cast_fromBool .U32 (¬ b))
      let i5 ← lift (i3 ^^^ i4)
      let bad1 ← lift (bad ||| i5)
      ok (cont (iter1, a2, bad1))
    else
      let a2 ← Array.index_usize a l
      let i3 ← keys.nonzero a2
      let i4 ← lift (UScalar.cast_fromBool .U32 false)
      let i5 ← lift (i3 ^^^ i4)
      let bad1 ← lift (bad ||| i5)
      let a3 := index_mut_back (i2 = 1#u8)
      ok (cont (iter1, a3, bad1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_secrets]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.read_secrets_loop1
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array (Array Std.U8 32#usize) 4#usize) (a1 : Array Bool 4#usize)
  (marks : Array Std.U8 4#usize) (bad : Std.U32) :
  Result ((Array Bool 4#usize) × Std.U32)
  := do
  loop
    (fun (iter1, a2, bad1) => keys.Keys.read_secrets_loop1.body me a marks
      iter1 a2 bad1)
    (iter, a1, bad)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_secrets]: loop body 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Keys.read_secrets_loop2.body
  (me : Std.Usize) (bytes1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) (bad : Std.U32)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 4#usize) × Std.U32 × Std.Usize) ((Array (alloc.vec.Vec Std.U32)
    4#usize) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, bad))
  | some j =>
    if j != me
    then
      let i ← keys.PIECE_LEN
      let (piece, out) ← keys.read_values bytes1 «at» i
      massert (j < 4#usize)
      let (v, index_mut_back) ← Array.index_mut_usize a j
      let a1 := index_mut_back v
      let a2 ← Array.update a1 j piece
      let bad1 ← lift (bad ||| out)
      let i1 ← keys.PIECE_LEN
      let i2 ← keys.VALUE_BYTES * i1
      let at1 ← «at» + i2
      ok (cont (iter1, a2, bad1, at1))
    else ok (cont (iter1, a, bad, «at»))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_secrets]: loop 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Keys.read_secrets_loop2
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) (bytes1 : Slice Std.U8)
  (bad : Std.U32) («at» : Std.Usize) :
  Result ((Array (alloc.vec.Vec Std.U32) 4#usize) × Std.U32)
  := do
  loop
    (fun (iter1, a1, bad1, at1) => keys.Keys.read_secrets_loop2.body me bytes1
      iter1 a1 bad1 at1)
    (iter, a, bad, «at»)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::read_secrets]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Keys.read_secrets
  (self : keys.Keys) (bytes1 : Slice Std.U8) (marks : Array Std.U8 4#usize) :
  Result (Std.U32 × keys.Keys)
  := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.kd)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes1 { start := 1#usize, «end» := 65#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let a := to_slice_mut_back s2
  let s3 ← lift (Array.to_slice a)
  ct.open_slice core.marker.CopyU8 s3
  let (a1, a2) ←
    keys.Keys.read_secrets_loop0 { start := 0#usize, «end» := params.PARTIES }
      self.seeds self.pair bytes1
  let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut self.cookie)
  let i ← keys.PK_AT
  let s5 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) bytes1 { start := 321#usize, «end» := i }
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
  let a3 ← Array.index_usize a1 self.me
  let bad ← keys.nonzero a3
  let a4 := to_slice_mut_back1 s6
  let (a5, bad1) ←
    keys.Keys.read_secrets_loop1 { start := 0#usize, «end» := params.PARTIES }
      self.me a2 self.lacks marks bad
  let «at» ← keys.PIECES_AT
  let (a6, bad2) ←
    keys.Keys.read_secrets_loop2 { start := 0#usize, «end» := params.PARTIES }
      self.me self.pieces bytes1 bad1 «at»
  ok (bad2,
    {
      self
        with
        kd := a,
        seeds := a1,
        pair := a2,
        lacks := a5,
        cookie := a4,
        pieces := a6
    })

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Keys}::decode]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Keys.decode
  (bytes1 : Slice Std.U8) : Result (core.result.Result keys.Keys Abort) := do
  let i := Slice.len bytes1
  let i1 ← keys.TAGS_AT
  let i2 ← keys.NAMES
  let i3 ← i1 + i2
  let i4 ← i3 + keys.MARKS
  let i5 ← keys.TAIL
  let i6 ← i4 + i5
  if i < i6
  then ok (core.result.Result.Err Abort.Key)
  else
    let i7 ← Slice.index_usize bytes1 0#usize
    let i8 ← lift (UScalar.cast .Usize i7)
    if i8 >= params.PARTIES
    then ok (core.result.Result.Err Abort.Key)
    else
      let i9 ← Slice.index_usize bytes1 0#usize
      let me ← lift (UScalar.cast .Usize i9)
      let marks ← keys.read_marks bytes1
      let i10 ← Array.index_usize marks 0#usize
      let (names, named) ← keys.read_names bytes1 me i10
      let i11 := Slice.len bytes1
      let b ← keys.marks_fit me marks i11
      if b
      then
        if named
        then
          let i12 := Slice.len bytes1
          let digest_at ← i12 - 64#usize
          let version := Array.repeat 4#usize 0#u8
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut version)
          let i13 ← digest_at - 4#usize
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
              { start := i13, «end» := digest_at }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          let version1 := to_slice_mut_back s2
          let s3 ← lift (Array.to_slice version1)
          ct.open_slice core.marker.CopyU8 s3
          let rules ← lift (core.num.U32.from_le_bytes version1)
          let i14 ← oracle.RULES
          if rules > i14
          then ok (core.result.Result.Err Abort.Key)
          else
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes1
                { «end» := digest_at }
            let a ← keys.stored_digest rules s4
            let s5 ← lift (Array.to_slice a)
            let s6 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes1
                { start := digest_at }
            let b1 ← code.same s5 s6
            if b1
            then
              let i15 ← keys.PK_AT
              let i16 ← keys.T0_AT
              let s7 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes1
                  { start := i15, «end» := i16 }
              let pk ← alloc.slice.Slice.to_vec core.clone.CloneU8 s7
              let s8 := alloc.vec.Vec.deref pk
              ct.open_slice core.marker.CopyU8 s8
              let s9 := alloc.vec.Vec.deref pk
              let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s9
              match o with
              | none => ok (core.result.Result.Err Abort.Key)
              | some «public» =>
                let (t0, outside) ← keys.read_low bytes1
                let s10 := alloc.vec.Vec.deref pk
                let s11 := alloc.vec.Vec.deref t0
                let no_t ← keys.t_outside s10 s11
                let a1 := Array.repeat 64#usize 0#u8
                let a2 := Array.repeat 32#usize 0#u8
                let a3 := Array.repeat 4#usize a2
                let a4 := Array.repeat 32#usize 0#u8
                let a5 := Array.repeat 4#usize a4
                let a6 := Array.repeat 4#usize false
                let a7 := Array.repeat 32#usize 0#u8
                let a8 ← keys.no_key_tags
                let (i17, keys1) ←
                  keys.Keys.read_secrets
                    {
                      me,
                      kd := a1,
                      seeds := a3,
                      pair := a5,
                      lacks := a6,
                      names,
                      cookie := a7,
                      pieces :=
                        (Array.make 4#usize [
                          alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
                          alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32
                          ]),
                      pk,
                      «public»,
                      t0,
                      key_tags := a8,
                      rules
                    } bytes1 marks
                let (i18, keys2) ← keys.Keys.read_key_tags keys1 bytes1 marks
                let bad ← lift (i17 ||| i18)
                if outside != 0#u32
                then ok (core.result.Result.Err Abort.Key)
                else
                  if no_t != 0#u32
                  then ok (core.result.Result.Err Abort.Key)
                  else
                    let i19 ← ct.open core.marker.CopyU32 bad
                    if i19 != 0#u32
                    then ok (core.result.Result.Err Abort.Key)
                    else ok (core.result.Result.Ok keys2)
            else ok (core.result.Result.Err Abort.Key)
        else ok (core.result.Result.Err Abort.Key)
      else ok (core.result.Result.Err Abort.Key)

/-- [nunatak_stateless::keys::pair_name]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.pair_name
  (kd0 : Array Std.U8 64#usize) (lower : Array Std.U8 32#usize)
  (higher : Array Std.U8 32#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let input := alloc.vec.Vec.with_capacity Std.U8 128#usize
  let s ← lift (Array.to_slice kd0)
  let input1 ← code.fixed input s
  let s1 ← lift (Array.to_slice lower)
  let input2 ← code.fixed input1 s1
  let s2 ← lift (Array.to_slice higher)
  let input3 ← code.fixed input2 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 9#usize [
        112#u8, 97#u8, 105#u8, 114#u8, 45#u8, 110#u8, 97#u8, 109#u8, 101#u8
        ]))
  let s4 := alloc.vec.Vec.deref input3
  let «name» ← oracle.view s3 s4
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input3
  let s5 ← lift (Array.to_slice «name»)
  ct.open_slice core.marker.CopyU8 s5
  ok «name»

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Dealing}::drop]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.Insts.CoreOpsDropDrop.drop_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : keys.Dealing) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × keys.Dealing)
    keys.Dealing)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (v, index_mut_back) ← Array.index_mut_usize self.pieces j
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let a := index_mut_back v1
    ok (cont (iter1, { self with pieces := a }))

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Dealing}::drop]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.Insts.CoreOpsDropDrop.drop_loop
  (iter : core.ops.range.Range Std.Usize) (self : keys.Dealing) :
  Result keys.Dealing
  := do
  loop
    (fun (iter1, self1) => keys.Dealing.Insts.CoreOpsDropDrop.drop_loop.body
      iter1 self1)
    (iter, self)

/-- [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Dealing}::drop]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Dealing.Insts.CoreOpsDropDrop.drop
  (self : keys.Dealing) : Result keys.Dealing := do
  let self1 ←
    keys.Dealing.Insts.CoreOpsDropDrop.drop_loop
      { start := 0#usize, «end» := params.PARTIES } self
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self1.seeds
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) self1.pair
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self1.cookies
  ok { self1 with seeds := a, pair := a1, cookies := a2 }

/-- Trait implementation: [nunatak_stateless::keys::{impl core::ops::drop::Drop for nunatak_stateless::keys::Dealing}]
    Source: 'nunatak-stateless/src/keys.rs' -/
@[reducible]
def _root_.nunatak_stateless.keys.Dealing.Insts.CoreOpsDropDrop : core.ops.drop.Drop keys.Dealing := {
  drop := keys.Dealing.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak_stateless::keys::key_from]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.key_from
  (stream : mldsa.keccak.Stream) :
  Result ((Array Std.U8 32#usize) × mldsa.keccak.Stream)
  := do
  let k := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut k)
  let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
  let k1 := to_slice_mut_back s1
  ok (k1, stream1)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.draw_loop0.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array (alloc.vec.Vec Std.U32) 4#usize)) (mldsa.keccak.Stream × (Array
    (alloc.vec.Vec Std.U32) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, a))
  | some j =>
    let (v, index_mut_back) ← Array.index_mut_usize a j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let (stream1, s1) ← nunatak.hash.uniform stream s
    let v1 := deref_mut_back s1
    let a1 := index_mut_back v1
    ok (cont (iter1, stream1, a1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.draw_loop0
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (mldsa.keccak.Stream × (Array (alloc.vec.Vec Std.U32) 4#usize))
  := do
  loop
    (fun (iter1, stream1, a1) => keys.Dealing.draw_loop0.body iter1 stream1 a1)
    (iter, stream, a)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.draw_loop1.body
  (s : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 4#usize)) (Array (alloc.vec.Vec Std.U32) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize s i
    let v ← Array.index_usize a 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i3 ← mldsa.ring.sub i1 i2
    let v1 ← Array.index_usize a 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i
    let i5 ← mldsa.ring.sub i3 i4
    let v2 ← Array.index_usize a 2#usize
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i
    let i7 ← mldsa.ring.sub i5 i6
    let (v3, index_mut_back) ← Array.index_mut_usize a 3#usize
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v3 i
    let v4 := index_mut_back1 i7
    let a1 := index_mut_back v4
    ok (cont (iter1, a1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.draw_loop1
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize) :
  Result (Array (alloc.vec.Vec Std.U32) 4#usize)
  := do
  loop
    (fun (iter1, a1) => keys.Dealing.draw_loop1.body s iter1 a1)
    (iter, a)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop body 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.draw_loop2.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array (Array Std.U8 32#usize) 4#usize)) (mldsa.keccak.Stream × (Array
    (Array Std.U8 32#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, a))
  | some j =>
    let (a1, stream1) ← keys.key_from stream
    let a2 ← Array.update a j a1
    ok (cont (iter1, stream1, a2))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop 2:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.draw_loop2
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (Array Std.U8 32#usize) 4#usize) :
  Result (mldsa.keccak.Stream × (Array (Array Std.U8 32#usize) 4#usize))
  := do
  loop
    (fun (iter1, stream1, a1) => keys.Dealing.draw_loop2.body iter1 stream1 a1)
    (iter, stream, a)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop body 4:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.draw_loop3_loop0.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (stream : mldsa.keccak.Stream)
  (a : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize))
    (mldsa.keccak.Stream × (Array (Array (Array Std.U8 32#usize) 4#usize)
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, a))
  | some l =>
    let (a1, stream1) ← keys.key_from stream
    let (a2, index_mut_back) ← Array.index_mut_usize a i
    let a3 ← Array.update a2 l a1
    let a4 := index_mut_back a3
    let a5 ← Array.index_usize a4 i
    let a6 ← Array.index_usize a5 l
    let (a7, index_mut_back1) ← Array.index_mut_usize a4 l
    let a8 ← Array.update a7 i a6
    let a9 := index_mut_back1 a8
    ok (cont (iter1, stream1, a9))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop 4:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.draw_loop3_loop0
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize) (i : Std.Usize) :
  Result (mldsa.keccak.Stream × (Array (Array (Array Std.U8 32#usize) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, stream1, a1) => keys.Dealing.draw_loop3_loop0.body i iter1
      stream1 a1)
    (iter, stream, a)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop body 3:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.draw_loop3.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize))
    (mldsa.keccak.Stream × (Array (Array (Array Std.U8 32#usize) 4#usize)
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (stream, a))
  | some i =>
    let i1 ← i + 1#usize
    let (stream1, a1) ←
      keys.Dealing.draw_loop3_loop0 { start := i1, «end» := params.PARTIES }
        stream a i
    ok (cont (iter1, stream1, a1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop 3:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.draw_loop3
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize) :
  Result (mldsa.keccak.Stream × (Array (Array (Array Std.U8 32#usize) 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, stream1, a1) => keys.Dealing.draw_loop3.body iter1 stream1 a1)
    (iter, stream, a)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop body 5:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.draw_loop4.body
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (Array Std.U8 32#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Array (Array Std.U8 32#usize) 4#usize)) (Array (Array Std.U8 32#usize)
    4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let (a1, stream1) ← keys.key_from stream
    let a2 ← Array.update a j a1
    ok (cont (iter1, stream1, a2))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]: loop 5:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.draw_loop4
  (iter : core.ops.range.Range Std.Usize) (stream : mldsa.keccak.Stream)
  (a : Array (Array Std.U8 32#usize) 4#usize) :
  Result (Array (Array Std.U8 32#usize) 4#usize)
  := do
  loop
    (fun (iter1, stream1, a1) => keys.Dealing.draw_loop4.body iter1 stream1 a1)
    (iter, stream, a)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::draw]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Dealing.draw
  (seed : Array Std.U8 32#usize) (tr : Array Std.U8 64#usize)
  (s : Slice Std.U32) :
  Result keys.Dealing
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        100#u8, 101#u8, 97#u8, 108#u8, 105#u8, 110#u8, 103#u8
        ]))
  let s2 ← lift (Array.to_slice tr)
  let stream ← oracle.prf seed s1 s2
  let i ← keys.PIECE_LEN
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 ← keys.PIECE_LEN
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let i2 ← keys.PIECE_LEN
  let v2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let i3 ← keys.PIECE_LEN
  let v3 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
  let a := Array.repeat 32#usize 0#u8
  let a1 := Array.repeat 4#usize a
  let a2 := Array.repeat 32#usize 0#u8
  let a3 := Array.repeat 4#usize a2
  let a4 := Array.repeat 4#usize a3
  let a5 := Array.repeat 32#usize 0#u8
  let a6 := Array.repeat 4#usize a5
  let i4 ← params.PARTIES - 1#usize
  let (stream1, a7) ←
    keys.Dealing.draw_loop0 { start := 0#usize, «end» := i4 } stream
      (Array.make 4#usize [ v, v1, v2, v3 ])
  let i5 ← keys.PIECE_LEN
  let a8 ← keys.Dealing.draw_loop1 { start := 0#usize, «end» := i5 } s a7
  let (stream2, a9) ←
    keys.Dealing.draw_loop2 { start := 0#usize, «end» := params.PARTIES }
      stream1 a1
  let (stream3, a10) ←
    keys.Dealing.draw_loop3 { start := 0#usize, «end» := params.PARTIES }
      stream2 a4
  let a11 ←
    keys.Dealing.draw_loop4 { start := 0#usize, «end» := params.PARTIES }
      stream3 a6
  ok { pieces := a8, seeds := a9, pair := a10, cookies := a11 }

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::digest]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.digest_loop0_loop0.body
  (a : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some l =>
    let a1 ← Array.index_usize a j
    let a2 ← Array.index_usize a1 l
    let s ← lift (Array.to_slice a2)
    let input1 ← code.fixed input s
    ok (cont (iter1, input1))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::digest]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.digest_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize)
  (input : alloc.vec.Vec Std.U8) (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => keys.Dealing.digest_loop0_loop0.body a j iter1
      input1)
    (iter, input)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::digest]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.digest_loop0.body
  (self : keys.Dealing) (iter : core.ops.range.Range Std.Usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some j =>
    let i ← keys.PIECE_LEN
    let i1 ← keys.VALUE_BYTES * i
    let bytes1 := alloc.vec.Vec.with_capacity Std.U8 i1
    let v ← Array.index_usize self.pieces j
    let s := alloc.vec.Vec.deref v
    let bytes2 ← keys.put_values s bytes1
    let s1 := alloc.vec.Vec.deref bytes2
    let input1 ← code.fixed input s1
    let a ← Array.index_usize self.seeds j
    let s2 ← lift (Array.to_slice a)
    let input2 ← code.fixed input1 s2
    let a1 ← Array.index_usize self.cookies j
    let s3 ← lift (Array.to_slice a1)
    let input3 ← code.fixed input2 s3
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) bytes2
    let i2 ← j + 1#usize
    let input4 ←
      keys.Dealing.digest_loop0_loop0 { start := i2, «end» := params.PARTIES }
        self.pair input3 j
    ok (cont (iter1, input4))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::digest]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.digest_loop0
  (iter : core.ops.range.Range Std.Usize) (self : keys.Dealing)
  (input : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => keys.Dealing.digest_loop0.body self iter1 input1)
    (iter, input)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::digest]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Dealing.digest
  (self : keys.Dealing) : Result (Array Std.U8 64#usize) := do
  let i ← keys.DRAWS_LEN
  let input := alloc.vec.Vec.with_capacity Std.U8 i
  let input1 ←
    keys.Dealing.digest_loop0 { start := 0#usize, «end» := params.PARTIES }
      self input
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        100#u8, 101#u8, 97#u8, 108#u8, 101#u8, 114#u8, 45#u8, 100#u8, 114#u8,
        97#u8, 119#u8, 115#u8
        ]))
  let s1 := alloc.vec.Vec.deref input1
  let digest ← oracle.view s s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input1
  ok digest

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::keys]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.Dealing.keys_loop.body
  (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (a2 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a3 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (alloc.vec.Vec
    Std.U32) 4#usize) × (Array (Array (alloc.vec.Vec (Array Std.U32 9#usize))
    4#usize) 4#usize)) ((Array (alloc.vec.Vec Std.U32) 4#usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a2, a3))
  | some w =>
    if w != me
    then
      let v ← Array.index_usize a w
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v
      massert (w < 4#usize)
      let (v2, index_mut_back) ← Array.index_mut_usize a2 w
      let a4 := index_mut_back v2
      let a5 ← Array.update a4 w v1
      let a6 ← Array.index_usize a1 me
      let i ← oracle.RULES
      let (chi, masks) ← tags.lasting a6 kd i w
      let s := alloc.vec.Vec.deref masks
      let v3 ← Array.index_usize a w
      let s1 := alloc.vec.Vec.deref v3
      let set ← tags.key_tags chi s s1
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
          masks
      let g ← keys.givers me w
      let v4 ←
        alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize
          core.clone.CloneU32) set
      let i1 ← Array.index_usize g 0#usize
      let _ ← Array.index_usize a3 w
      massert (i1 < 4#usize)
      let (a7, index_mut_back1) ← Array.index_mut_usize a3 w
      let (v5, index_mut_back2) ← Array.index_mut_usize a7 i1
      let a8 := index_mut_back2 v5
      let a9 := index_mut_back1 a8
      let (a10, index_mut_back3) ← Array.index_mut_usize a9 w
      let a11 ← Array.update a10 i1 v4
      let i2 ← Array.index_usize g 1#usize
      let a12 := index_mut_back3 a11
      let _ ← Array.index_usize a12 w
      massert (i2 < 4#usize)
      let (a13, index_mut_back4) ← Array.index_mut_usize a12 w
      let (v6, index_mut_back5) ← Array.index_mut_usize a13 i2
      let a14 := index_mut_back5 v6
      let a15 := index_mut_back4 a14
      let (a16, index_mut_back6) ← Array.index_mut_usize a15 w
      let a17 ← Array.update a16 i2 set
      let a18 := index_mut_back6 a17
      ok (cont (iter1, a5, a18))
    else ok (cont (iter1, a2, a3))

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::keys]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.Dealing.keys_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a1 : Array (Array Std.U8 32#usize) 4#usize) (me : Std.Usize)
  (kd : Array Std.U8 64#usize) (a2 : Array (alloc.vec.Vec Std.U32) 4#usize)
  (a3 : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize)
  :
  Result ((Array (alloc.vec.Vec Std.U32) 4#usize) × (Array (Array
    (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize) 4#usize))
  := do
  loop
    (fun (iter1, a4, a5) => keys.Dealing.keys_loop.body a a1 me kd iter1 a4 a5)
    (iter, a2, a3)

/-- [nunatak_stateless::keys::{nunatak_stateless::keys::Dealing}::keys]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.Dealing.keys
  (self : keys.Dealing) (me : Std.Usize) (kd : Array Std.U8 64#usize)
  (pk : Slice Std.U8) («public» : mldsa.verify.PublicKey) (t0 : Slice Std.I32)
  :
  Result keys.Keys
  := do
  let a ← Array.index_usize self.pair me
  let a1 := Array.repeat 4#usize false
  let a2 := Array.repeat 4#usize link.UNNAMED
  let a3 ← Array.index_usize self.cookies me
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 pk
  let pk1 ← mldsa.verify.PublicKey.Insts.CoreCloneClone.clone «public»
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneI32 t0
  let a4 ← keys.no_key_tags
  let i ← oracle.RULES
  let a5 := Array.repeat 32#usize 0#u8
  let a6 ← Array.update self.seeds me a5
  let (a7, a8) ←
    keys.Dealing.keys_loop { start := 0#usize, «end» := params.PARTIES }
      self.pieces self.seeds me kd
      (Array.make 4#usize [
        alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new
        Std.U32, alloc.vec.Vec.new Std.U32
        ]) a4
  ok
    {
      me,
      kd,
      seeds := a6,
      pair := a,
      lacks := a1,
      names := a2,
      cookie := a3,
      pieces := a7,
      pk := v,
      «public» := pk1,
      t0 := v1,
      key_tags := a8,
      rules := i
    }

/-- [nunatak_stateless::keys::whole]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.whole_loop0.body
  (parts : mldsa.encode.SecretParts) (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (mldsa.encode.SecretParts × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, s))
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize parts.s1 i1
    let i3 ← Array.index_usize a i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s
        i
    let s1 := index_mut_back i3
    ok (cont (iter1, s1))

/-- [nunatak_stateless::keys::whole]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.whole_loop0
  (iter : core.ops.range.Range Std.Usize) (parts : mldsa.encode.SecretParts)
  (s : alloc.vec.Vec Std.U32) :
  Result (mldsa.encode.SecretParts × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, s1) => keys.whole_loop0.body parts iter1 s1)
    (iter, s)

/-- [nunatak_stateless::keys::whole]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.whole_loop1.body
  (parts : mldsa.encode.SecretParts) (iter : core.ops.range.Range Std.Usize)
  (s : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize parts.s2 i1
    let i3 ← Array.index_usize a i2
    let i4 ← params.NONCE_LEN + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s
        i4
    let s1 := index_mut_back i3
    ok (cont (iter1, s1))

/-- [nunatak_stateless::keys::whole]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.whole_loop1
  (iter : core.ops.range.Range Std.Usize) (parts : mldsa.encode.SecretParts)
  (s : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, s1) => keys.whole_loop1.body parts iter1 s1)
    (iter, s)

/-- [nunatak_stateless::keys::whole]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.whole
  (parts : mldsa.encode.SecretParts) : Result (alloc.vec.Vec Std.U32) := do
  let i ← keys.PIECE_LEN
  let s ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let (parts1, s1) ←
    keys.whole_loop0 { start := 0#usize, «end» := params.NONCE_LEN } parts s
  keys.whole_loop1 { start := 0#usize, «end» := params.COMMIT_LEN } parts1 s1

/-- [nunatak_stateless::keys::long]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.long_loop.body
  (s : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (outside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let i1 ← Slice.index_usize s i
    let i2 ← mldsa.ring.add i1 4#u32
    let i3 ← i2 + 2147483639#u32
    let i4 ← i3 >>> 31#i32
    let outside1 ← lift (outside ||| i4)
    ok (cont (iter1, outside1))

/-- [nunatak_stateless::keys::long]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.long_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (outside : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, outside1) => keys.long_loop.body s iter1 outside1)
    (iter, outside)

/-- [nunatak_stateless::keys::long]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.long (s : Slice Std.U32) : Result Std.U32 := do
  let i := Slice.len s
  keys.long_loop { start := 0#usize, «end» := i } s 0#u32

/-- [nunatak_stateless::keys::public_vector]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.public_vector_loop.body
  (s : Slice Std.U32) (product : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        product i
    let i2 ← params.NONCE_LEN + i
    let i3 ← Slice.index_usize s i2
    let i4 ← mldsa.ring.add i1 i3
    let i5 ← i / 256#usize
    let i6 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize t i5
    let a1 ← Array.update a i6 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_stateless::keys::public_vector]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.public_vector_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32)
  (product : alloc.vec.Vec Std.U32)
  (t : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, t1) => keys.public_vector_loop.body s product iter1 t1)
    (iter, t)

/-- [nunatak_stateless::keys::public_vector]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.public_vector
  (rho : Array Std.U8 32#usize) (s : Slice Std.U32) :
  Result ((Array (Array Std.U32 256#usize) 8#usize) × Bool)
  := do
  let (a, expanded) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 rho
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U32) s { «end» := params.NONCE_LEN }
  let product ← pieces.times_a a s1
  let a1 := Array.repeat 256#usize 0#u32
  let t := Array.repeat 8#usize a1
  let t1 ←
    keys.public_vector_loop { start := 0#usize, «end» := params.COMMIT_LEN } s
      product t
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) product
  ok (t1, expanded)

/-- [nunatak_stateless::keys::differ]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.differ_loop0_loop0.body
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize))
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some j =>
    let a1 ← Slice.index_usize a r
    let i ← Array.index_usize a1 j
    let a2 ← Slice.index_usize b r
    let i1 ← Array.index_usize a2 j
    let i2 ← lift (i ^^^ i1)
    let d1 ← lift (d ||| i2)
    ok (cont (iter1, d1))

/-- [nunatak_stateless::keys::differ]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.differ_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 256#usize))
  (b : Slice (Array Std.U32 256#usize)) (d : Std.U32) (r : Std.Usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => keys.differ_loop0_loop0.body a b r iter1 d1)
    (iter, d)

/-- [nunatak_stateless::keys::differ]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.differ_loop0.body
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some r =>
    let d1 ←
      keys.differ_loop0_loop0 { start := 0#usize, «end» := 256#usize } a b d r
    ok (cont (iter1, d1))

/-- [nunatak_stateless::keys::differ]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.differ_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 256#usize))
  (b : Slice (Array Std.U32 256#usize)) (d : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => keys.differ_loop0.body a b iter1 d1)
    (iter, d)

/-- [nunatak_stateless::keys::differ]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.differ
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize)) :
  Result Std.U32
  := do
  let d ← keys.differ_loop0 { start := 0#usize, «end» := params.K } a b 0#u32
  let i ← lift (core.num.U32.wrapping_sub 0#u32 d)
  i >>> 31#i32

/-- [nunatak_stateless::keys::t_bytes]: loop body 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.t_bytes_loop0_loop0.body
  (t : Slice (Array Std.U32 256#usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Slice.index_usize t r
    let i ← Array.index_usize a j
    let a1 ← lift (core.num.U32.to_le_bytes i)
    let s ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::t_bytes]: loop 1:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.t_bytes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec Std.U8) (r : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.t_bytes_loop0_loop0.body t r iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::t_bytes]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.t_bytes_loop0.body
  (t : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let out1 ←
      keys.t_bytes_loop0_loop0 { start := 0#usize, «end» := 256#usize } t out r
    ok (cont (iter1, out1))

/-- [nunatak_stateless::keys::t_bytes]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.t_bytes_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Slice (Array Std.U32 256#usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => keys.t_bytes_loop0.body t iter1 out1)
    (iter, out)

/-- [nunatak_stateless::keys::t_bytes]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.t_bytes
  (t : Slice (Array Std.U32 256#usize)) : Result (alloc.vec.Vec Std.U8) := do
  let i ← 4#usize * params.COMMIT_LEN
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  keys.t_bytes_loop0 { start := 0#usize, «end» := params.K } t out

/-- [nunatak_stateless::keys::blank]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.blank_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (acc : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Slice.index_usize x i
    let acc1 ← lift (acc ||| i1)
    ok (cont (iter1, acc1))

/-- [nunatak_stateless::keys::blank]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.blank_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8) (acc : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, acc1) => keys.blank_loop.body x iter1 acc1)
    (iter, acc)

/-- [nunatak_stateless::keys::blank]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.blank (x : Slice Std.U8) : Result Bool := do
  let i := Slice.len x
  let acc ← keys.blank_loop { start := 0#usize, «end» := i } x 0#u8
  ct.open core.core.marker.CopyBool (acc = 0#u8)

/-- [nunatak_stateless::keys::deal_out]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.deal_out_loop.body
  (deal : keys.Dealing) (kd : Array Std.U8 64#usize) (pk : Slice Std.U8)
  (t0 : Slice Std.I32) («public» : mldsa.verify.PublicKey)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) 4#usize)) (Array
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some me =>
    let k ← keys.Dealing.keys deal me kd pk «public» t0
    let z ← keys.Keys.encode k
    massert (me < 4#usize)
    let (z1, index_mut_back) ← Array.index_mut_usize out me
    let out1 := index_mut_back z1
    let a ← Array.update out1 me z
    ok (cont (iter1, a))

/-- [nunatak_stateless::keys::deal_out]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.deal_out_loop
  (iter : core.ops.range.Range Std.Usize) (deal : keys.Dealing)
  (kd : Array Std.U8 64#usize) (pk : Slice Std.U8) (t0 : Slice Std.I32)
  («public» : mldsa.verify.PublicKey)
  (out : Array (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) 4#usize) :
  Result (Array (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) 4#usize)
  := do
  loop
    (fun (iter1, out1) => keys.deal_out_loop.body deal kd pk t0 «public» iter1
      out1)
    (iter, out)

/-- [nunatak_stateless::keys::deal_out]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.deal_out
  (deal : keys.Dealing) (kd : Array Std.U8 64#usize) (pk : Slice Std.U8)
  («public» : Option mldsa.verify.PublicKey) (t0 : Slice Std.I32) :
  Result (core.result.Result (Array (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    4#usize) Abort)
  := do
  match «public» with
  | none => ok (core.result.Result.Err Abort.Key)
  | some public1 =>
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U8)
    let z1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U8)
    let z2 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U8)
    let z3 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (alloc.vec.Vec.new Std.U8)
    let out ←
      keys.deal_out_loop { start := 0#usize, «end» := params.PARTIES } deal kd
        pk t0 public1 (Array.make 4#usize [ z, z1, z2, z3 ])
    ok (core.result.Result.Ok out)

/-- [nunatak_stateless::keys::import]: loop body 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.keys.import_loop.body
  (low : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (t0 : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t0)
  | some i =>
    let i1 ← i / 256#usize
    let i2 ← i % 256#usize
    let a ← Array.index_usize low i1
    let i3 ← Array.index_usize a i2
    let i4 ← mldsa.ring.centre i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        t0 i
    let t01 := index_mut_back i4
    ok (cont (iter1, t01))

/-- [nunatak_stateless::keys::import]: loop 0:
    Source: 'nunatak-stateless/src/keys.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.keys.import_loop
  (iter : core.ops.range.Range Std.Usize)
  (low : Array (Array Std.U32 256#usize) 8#usize) (t0 : alloc.vec.Vec Std.I32)
  :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, t01) => keys.import_loop.body low iter1 t01)
    (iter, t0)

/-- [nunatak_stateless::keys::import]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.import
  (sk : Slice Std.U8) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (Array (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
    4#usize) Abort)
  := do
  let i := Slice.len sk
  let i1 ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa65
  if i != i1
  then ok (core.result.Result.Err Abort.Key)
  else
    let s ← lift (Array.to_slice seed)
    let b ← keys.blank s
    if b
    then ok (core.result.Result.Err Abort.Key)
    else
      let parts ← mldsa.encode.sk_decode mldsa.params.Set.MlDsa65 sk
      let s1 ← keys.whole parts
      let s2 := alloc.vec.Vec.deref s1
      let (t, expanded) ← keys.public_vector parts.rho s2
      let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.PK_LEN
      let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut t)
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
      let (s5, s6) ←
        mldsa.sign.split_public mldsa.params.Set.MlDsa65 parts.rho s3 s4
      let pk1 := deref_mut_back s6
      let s7 := alloc.vec.Vec.deref pk1
      ct.open_slice core.marker.CopyU8 s7
      let s8 ← lift (Array.to_slice parts.tr)
      ct.open_slice core.marker.CopyU8 s8
      let s9 := alloc.vec.Vec.deref s1
      let i2 ← keys.long s9
      let t1 := to_slice_mut_back s5
      let s10 ← lift (Array.to_slice t1)
      let s11 ← lift (Array.to_slice parts.t0)
      let i3 ← keys.differ s10 s11
      let bad ← lift (i2 ||| i3)
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
          parts.s1
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
          parts.s2
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) parts.key
      let s12 := alloc.vec.Vec.deref pk1
      let «public» ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s12
      let i4 ← ct.open core.marker.CopyU32 bad
      if i4 != 0#u32
      then
        let _ ←
          alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes) s1
        ok (core.result.Result.Err Abort.Key)
      else
        if expanded
        then
          let s13 := alloc.vec.Vec.deref pk1
          let a ← mldsa.hash.tr s13
          let b1 ←
            core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a
              parts.tr
          if b1
          then
            let _ ←
              alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) s1
            ok (core.result.Result.Err Abort.Key)
          else
            let b2 := core.option.Option.is_none «public»
            if b2
            then
              let _ ←
                alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) s1
              ok (core.result.Result.Err Abort.Key)
            else
              let t0 ←
                alloc.vec.from_elem core.clone.CloneI32 0#i32 params.COMMIT_LEN
              let t01 ←
                keys.import_loop
                  { start := 0#usize, «end» := params.COMMIT_LEN } t1 t0
              let s14 := alloc.vec.Vec.deref s1
              let deal ← keys.Dealing.draw seed parts.tr s14
              let _ ←
                alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) s1
              let s15 := alloc.vec.Vec.deref pk1
              let input ← code.fixed (alloc.vec.Vec.new Std.U8) s15
              let s16 ← lift (Array.to_slice t)
              let v ← keys.t_bytes s16
              let s17 := alloc.vec.Vec.deref v
              let input1 ← code.fixed input s17
              let a1 ← keys.Dealing.digest deal
              let s18 ← lift (Array.to_slice a1)
              let input2 ← code.fixed input1 s18
              let s19 ←
                lift (Array.to_slice
                  (Array.make 10#usize [
                    107#u8, 101#u8, 121#u8, 45#u8, 100#u8, 105#u8, 103#u8,
                    101#u8, 115#u8, 116#u8
                    ]))
              let s20 := alloc.vec.Vec.deref input2
              let kd ← oracle.view s19 s20
              let s21 := alloc.vec.Vec.deref pk1
              let s22 := alloc.vec.Vec.deref t01
              keys.deal_out deal kd s21 «public» s22
        else
          let _ ←
            alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes) s1
          ok (core.result.Result.Err Abort.Key)

/-- [nunatak_stateless::keys::generate]:
    Source: 'nunatak-stateless/src/keys.rs' -/
def _root_.nunatak_stateless.keys.generate
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result ((alloc.vec.Vec Std.U8) × (Array
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) 4#usize)) Abort)
  := do
  let s ← lift (Array.to_slice seed)
  let b ← keys.blank s
  if b
  then ok (core.result.Result.Err Abort.Key)
  else
    let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.PK_LEN
    let i ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa65
    let sk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
    let s1 ←
      lift (Array.to_slice
        (Array.make 9#usize [
          115#u8, 116#u8, 111#u8, 99#u8, 107#u8, 45#u8, 107#u8, 101#u8, 121#u8
          ]))
    let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let stock ← oracle.derive seed s1 s2
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pk)
    let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut sk)
    let (made, s5, s6) ← mldsa.sign.keygen mldsa.params.Set.MlDsa65 stock s3 s4
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) stock
    if made
    then
      let s7 ←
        lift (Array.to_slice
          (Array.make 6#usize [
            100#u8, 101#u8, 97#u8, 108#u8, 101#u8, 114#u8
            ]))
      let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
      let dealer ← oracle.derive seed s7 s8
      let sk1 := deref_mut_back1 s6
      let s9 := alloc.vec.Vec.deref sk1
      let keys1 ← keys.import s9 dealer
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) sk1
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) dealer
      match keys1 with
      | core.result.Result.Ok keys2 =>
        let pk1 := deref_mut_back s5
        ok (core.result.Result.Ok (pk1, keys2))
      | core.result.Result.Err e => ok (core.result.Result.Err e)
    else
      let sk1 := deref_mut_back1 s6
      let _ ←
        alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) sk1
      ok (core.result.Result.Err Abort.Key)

end nunatak_stateless
