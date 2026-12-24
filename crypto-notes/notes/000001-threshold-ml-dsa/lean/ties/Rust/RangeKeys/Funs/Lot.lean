-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
import Rust.RangeKeys.Ext
import Rust.RangeKeys.Funs.Shape
import Rust.RangeKeys.Funs.Share
import Rust.RangeKeys.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : Ext]

/-- [range_keys::lot::shuffle]: loop body 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.shuffle_loop.body
  (draws : Slice Std.U32) (all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done order)
  | some j =>
    let i ← 1#usize + j
    let i1 ← Slice.index_usize draws i
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 ← all - j
    let i4 ← i2 % i3
    let r ← j + i4
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut order)
    let s1 ← core.slice.Slice.swap s j r
    let order1 := deref_mut_back s1
    ok (cont (iter1, order1))

/-- [range_keys::lot::shuffle]: loop 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.shuffle_loop
  (iter : core.ops.range.Range Std.Usize) (draws : Slice Std.U32)
  (all : Std.Usize) (order : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, order1) => lot.shuffle_loop.body draws all iter1 order1)
    (iter, order)

/-- [range_keys::lot::shuffle]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.shuffle
  (draws : Slice Std.U32) (all : Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let order ← share.every all
  lot.shuffle_loop { start := 0#usize, «end» := all } draws all order

/-- [range_keys::lot::sort]: loop body 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.sort_loop0.body
  (key : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (spare : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done spare)
  | some a =>
    if a != key
    then let spare1 ← alloc.vec.Vec.push spare a
         ok (cont (iter1, spare1))
    else ok (cont (iter1, spare))

/-- [range_keys::lot::sort]: loop 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.sort_loop0
  (iter : core.ops.range.Range Std.Usize) (key : Std.Usize)
  (spare : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, spare1) => lot.sort_loop0.body key iter1 spare1)
    (iter, spare)

/-- [range_keys::lot::sort]: loop body 1:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.sort_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (order : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (spare : alloc.vec.Vec Std.Usize) (kept : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) ×
    (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (spare, kept))
  | some j =>
    if j < i1
    then
      let i3 ←
        shape.Shape.key_lots
          { nonces := i, spare_nonces := i1, spare_keys := i2 }
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          order j
      let i5 ← i3 + i4
      let spare1 ← alloc.vec.Vec.push spare i5
      ok (cont (iter1, spare1, kept))
    else
      let i3 ←
        shape.Shape.key_lots
          { nonces := i, spare_nonces := i1, spare_keys := i2 }
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          order j
      let i5 ← i3 + i4
      let kept1 ← alloc.vec.Vec.push kept i5
      ok (cont (iter1, spare, kept1))

/-- [range_keys::lot::sort]: loop 1:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.sort_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (order : alloc.vec.Vec Std.Usize)
  (spare : alloc.vec.Vec Std.Usize) (kept : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, spare1, kept1) => lot.sort_loop1.body i i1 i2 order iter1
      spare1 kept1)
    (iter, spare, kept)

/-- [range_keys::lot::sort]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.sort
  (group : shape.Group) (shape1 : shape.Shape) (deal1 : Array Std.U8 64#usize)
  (dealer : Std.U8) :
  Result lot.Sorted
  := do
  let i ← shape.Shape.kept shape1 group
  let all ← i + shape1.spare_nonces
  let i1 ← 1#usize + all
  let draws ← label.spares deal1 dealer i1
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) draws
      0#usize
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← shape.Shape.key_lots shape1
  let key ← i3 % i4
  let s := alloc.vec.Vec.deref draws
  let order ← lot.shuffle s all
  let i5 ← shape.Shape.key_lots shape1
  let spare ←
    lot.sort_loop0 { start := 0#usize, «end» := i5 } key (alloc.vec.Vec.new
      Std.Usize)
  let (spare1, kept) ←
    lot.sort_loop1 { start := 0#usize, «end» := all } shape1.nonces
      shape1.spare_nonces shape1.spare_keys order spare (alloc.vec.Vec.new
      Std.Usize)
  ok { key, spare := spare1, kept }

/-- [range_keys::lot::close_nonce]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.close_nonce
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (a : Std.Usize)
  (op : Array Std.U8 51#usize) (w : Array (Array Std.U32 256#usize) 6#usize)
  (bits : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let i ← lift (UScalar.cast .U16 a)
  let (digest, body) ← label.commit_nonce sid dealer i op bits
  let rounded ← nilas.vector.enc_vector w bits
  let body1 ← nilas.vector.add_rotated_bits body rounded 0#u16 bits
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) rounded
  let s ← lift (Array.to_slice body1)
  let out1 ← nilas.vector.put_polys out s nilas.suite.K bits
  ok (digest, out1)

/-- [range_keys::lot::close_key]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.close_key
  (sid : Array Std.U8 64#usize) (dealer : Std.U8) (a : Std.Usize)
  (op : Array Std.U8 51#usize) (t : Array (Array Std.U32 256#usize) 6#usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
  := do
  let i ← lift (UScalar.cast .U16 a)
  let (digest, body) ← label.commit_key sid dealer i op
  let body1 ← nilas.vector.add_rotated body t 0#u16
  let s ← lift (Array.to_slice body1)
  let out1 ← nilas.vector.put_polys out s nilas.suite.K nilas.vector.Q_BITS
  ok (digest, out1)

/-- [range_keys::lot::form]: loop body 1:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.form_loop0_loop0.body
  («at» : Std.Usize) (x1 : Array (Array Std.I32 256#usize) 5#usize)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some j =>
    let a ← Array.index_usize x1 i
    let i1 ← Array.index_usize a j
    let i2 ← mldsa.ring.from_signed i1
    let i3 ← 2#usize * shape.SEED
    let i4 ← «at» + i3
    let i5 ← 256#usize * i
    let i6 ← i4 + i5
    let i7 ← i6 + j
    let s ← Slice.update values i7 i2
    ok (cont (iter1, s))

/-- [range_keys::lot::form]: loop 1:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.form_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  («at» : Std.Usize) (x1 : Array (Array Std.I32 256#usize) 5#usize)
  (i : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => lot.form_loop0_loop0.body «at» x1 i iter1 values1)
    (iter, values)

/-- [range_keys::lot::form]: loop body 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.form_loop0.body
  («at» : Std.Usize) (x1 : Array (Array Std.I32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let values1 ←
      lot.form_loop0_loop0 { start := 0#usize, «end» := 256#usize } values «at»
        x1 i
    ok (cont (iter1, values1))

/-- [range_keys::lot::form]: loop 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.form_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  («at» : Std.Usize) (x1 : Array (Array Std.I32 256#usize) 5#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, values1) => lot.form_loop0.body «at» x1 iter1 values1)
    (iter, values)

/-- [range_keys::lot::form]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.form
  (group : shape.Group) (shape1 : shape.Shape) (sid : Array Std.U8 64#usize)
  (dealer : Std.U8) (a : Std.Usize) (values : Slice Std.U32) (slot : Std.Usize)
  (bodies : alloc.vec.Vec Std.U8) :
  Result ((Array Std.U8 64#usize) × (Slice Std.U32) × (alloc.vec.Vec Std.U8))
  := do
  let i ← shape.LOT
  let «at» ← i * slot
  let i1 ← shape.Shape.key_lots shape1
  let (key, one, two) ←
    if a < i1
    then ok (true, group.row.s1, group.row.s2)
    else ok (false, group.row.y1, group.row.y2)
  let seed ← wire.seed_bytes values «at»
  let i2 ← lift (UScalar.cast .U16 a)
  let (opening, x1, x2) ← label.draw sid dealer i2 seed one two
  let s := alloc.vec.Vec.deref opening
  let bytes ← wire.seed_bytes s 0#usize
  let w ← nilas.vector.image group.basis.a x1 x2
  let i3 ← «at» + shape.SEED
  let i4 ← 2#usize * shape.SEED
  let i5 ← «at» + i4
  let (s1, index_mut_back) ←
    core.slice.index.Slice.index_mut
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) values
      { start := i3, «end» := i5 }
  let s2 := alloc.vec.Vec.deref opening
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 s2
  let values1 := index_mut_back s3
  let values2 ←
    lot.form_loop0 { start := 0#usize, «end» := nilas.suite.L } values1 «at» x1
  let (bodies1, digest) ←
    if key
    then
      do
      let (digest1, bodies2) ← lot.close_key sid dealer a bytes w bodies
      ok (bodies2, digest1)
    else
      do
      let (digest1, bodies2) ←
        lot.close_nonce sid dealer a bytes w group.row.w_bits bodies
      ok (bodies2, digest1)
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) seed
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) opening
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) x1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) x2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w
  ok (digest, values2, bodies1)

/-- [range_keys::lot::{range_keys::lot::Layout}::place]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.Layout.place
  (self : lot.Layout) (v : Std.Usize) (j : Std.Usize) :
  Result (Std.U8 × Std.Usize)
  := do
  let i ← v * self.width
  let x ← i + j
  let p := alloc.vec.Vec.len self.dealers
  let i1 ← x % p
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.dealers i1
  let i3 ← x % p
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) self.kept i3
  let i4 ← x / p
  let i5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1 i4
  ok (i2, i5)

/-- [range_keys::lot::{range_keys::lot::Layout}::new]: loop body 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.Layout.new_loop.body
  (group : shape.Group) (shape1 : shape.Shape) (deal1 : Array Std.U8 64#usize)
  (dealers : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.Usize))) (alloc.vec.Vec (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some j =>
    let i ← Slice.index_usize dealers j
    let s ← lot.sort group shape1 deal1 i
    let kept1 ← alloc.vec.Vec.push kept s.kept
    ok (cont (iter1, kept1))

/-- [range_keys::lot::{range_keys::lot::Layout}::new]: loop 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (group : shape.Group)
  (shape1 : shape.Shape) (deal1 : Array Std.U8 64#usize)
  (dealers : Slice Std.U8) (kept : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, kept1) => lot.Layout.new_loop.body group shape1 deal1 dealers
      iter1 kept1)
    (iter, kept)

/-- [range_keys::lot::{range_keys::lot::Layout}::new]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.Layout.new
  (group : shape.Group) (shape1 : shape.Shape) (deal1 : Array Std.U8 64#usize)
  (dealers : Slice Std.U8) :
  Result lot.Layout
  := do
  let i := Slice.len dealers
  let kept ←
    lot.Layout.new_loop { start := 0#usize, «end» := i } group shape1 deal1
      dealers (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize))
  let i1 := Slice.len dealers
  let nonces ← shape.Shape.usable shape1 group i1
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 dealers
  let i2 ← group.f + 1#usize
  ok { dealers := v, kept, nonces, width := i2 }

/-- [range_keys::lot::MINUS]
    Source: 'range-keys/src/lot.rs' -/
@[global_simps, irreducible] def _root_.range_keys.lot.MINUS : Std.U16 := 256#u16

/-- [range_keys::lot::open_key]: loop body 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.open_key_loop.body
  (sid : Array Std.U8 64#usize) (dealers : Slice Std.U8)
  (lots : Slice Std.Usize) (digests : Slice Std.U8) (openings : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize) × Bool) ((Array (Array Std.U32 256#usize) 6#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some j =>
    let i ← shape.SEED_LEN
    let i1 ← i * j
    let opening ← wire.seed_at openings i1
    let i2 ← Slice.index_usize dealers j
    let i3 ← Slice.index_usize lots j
    let i4 ← lift (UScalar.cast .U16 i3)
    let (digest, pad) ← label.commit_key sid i2 i4 opening
    let i5 ← 64#usize * j
    let b ← nilas.commit.digest_at digests i5 digest
    let good1 ← if b
                then ok good
                else ok false
    let out1 ← nilas.vector.add_rotated out pad lot.MINUS
    ok (cont (iter1, out1, good1))

/-- [range_keys::lot::open_key]: loop 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.open_key_loop
  (iter : core.ops.range.Range Std.Usize) (sid : Array Std.U8 64#usize)
  (dealers : Slice Std.U8) (lots : Slice Std.Usize) (digests : Slice Std.U8)
  (openings : Slice Std.U8) (out : Array (Array Std.U32 256#usize) 6#usize)
  (good : Bool) :
  Result ((Array (Array Std.U32 256#usize) 6#usize) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => lot.open_key_loop.body sid dealers lots
      digests openings iter1 out1 good1)
    (iter, out, good)

/-- [range_keys::lot::open_key]:
    Source: 'range-keys/src/lot.rs' -/
def _root_.range_keys.lot.open_key
  (sid : Array Std.U8 64#usize) (dealers : Slice Std.U8)
  (lots : Slice Std.Usize) (digests : Slice Std.U8) (openings : Slice Std.U8)
  (sum : Array (Array Std.U32 256#usize) 6#usize) :
  Result (core.result.Result (Array (Array Std.U32 256#usize) 6#usize) Abort)
  := do
  let i := Slice.len openings
  let i1 := Slice.len dealers
  let i2 ← shape.SEED_LEN
  let i3 ← i2 * i1
  if i != i3
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let good ← wire.seeds_fit openings
    let i4 := Slice.len dealers
    let (out, good1) ←
      lot.open_key_loop { start := 0#usize, «end» := i4 } sid dealers lots
        digests openings sum good
    if good1
    then ok (core.result.Result.Ok out)
    else ok (core.result.Result.Err Abort.Opening)

/-- [range_keys::lot::{range_keys::lot::Layout}::open]: loop body 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop_body]
def _root_.range_keys.lot.Layout.open_loop.body
  (v : alloc.vec.Vec Std.U8) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (i : Std.Usize) (i1 : Std.Usize) (sid : Array Std.U8 64#usize)
  (v2 : Std.Usize) (openings : Slice Std.U8) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (digests : alloc.vec.Vec Std.U8)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (Array (Array Std.U32 256#usize) 6#usize)) ((alloc.vec.Vec
    Std.U8) × (Array (Array Std.U32 256#usize) 6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (digests, out))
  | some j =>
    let (dealer, a) ←
      lot.Layout.place { dealers := v, kept := v1, nonces := i, width := i1 }
        v2 j
    let i2 ← shape.SEED_LEN
    let i3 ← i2 * j
    let opening ← wire.seed_at openings i3
    let i4 ← lift (UScalar.cast .U16 a)
    let (digest, pad) ← label.commit_nonce sid dealer i4 opening bits
    let s ← lift (Array.to_slice digest)
    let digests1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s
    let out1 ← nilas.vector.add_rotated_bits out pad lot.MINUS bits
    ok (cont (iter1, digests1, out1))

/-- [range_keys::lot::{range_keys::lot::Layout}::open]: loop 0:
    Source: 'range-keys/src/lot.rs' -/
@[rust_loop]
def _root_.range_keys.lot.Layout.open_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (i1 : Std.Usize) (sid : Array Std.U8 64#usize) (v2 : Std.Usize)
  (openings : Slice Std.U8) (bits : Std.U32) (digests : alloc.vec.Vec Std.U8)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, digests1, out1) => lot.Layout.open_loop.body v v1 i i1 sid v2
      openings bits iter1 digests1 out1)
    (iter, digests, out)

/-- [range_keys::lot::{range_keys::lot::Layout}::open]:
    Source: 'range-keys/src/lot.rs' -/
@[reducible]
def _root_.range_keys.lot.Layout.open
  (self : lot.Layout) (sid : Array Std.U8 64#usize) (v : Std.Usize)
  (openings : Slice Std.U8) (sum : Array (Array Std.U32 256#usize) 6#usize)
  (bits : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  lot.Layout.open_loop { start := 0#usize, «end» := self.width } self.dealers
    self.kept self.nonces self.width sid v openings bits (alloc.vec.Vec.new
    Std.U8) sum

end range_keys
