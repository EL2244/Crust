-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelped.Types
import Rust.PingoHelped.Ext
import Rust.PingoHelped.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::nonce::secret]:
    Source: 'glaze/helped/src/nonce.rs' -/
def _root_.glaze_helped.nonce.secret
  (r : glaze.draw.Draw) :
  Result ((zeroize.Zeroizing (Array Std.U8 64#usize)) × glaze.draw.Draw)
  := do
  let a := Array.repeat 64#usize 0#u8
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (r1, s1) ← glaze.draw.Draw.fill r s
  let a2 := index_mut_back s1
  let out1 := deref_mut_back a2
  ok (out1, r1)

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::with]:
    Source: 'glaze/helped/src/nonce.rs' -/
def _root_.glaze_helped.nonce.Samplers.with
  (row : pingo.params.Row) (cell : Std.U32) : Result nonce.Samplers := do
  let v ← pingo.shape.variances row
  let i ← Array.index_usize v 0#usize
  let i1 ← lift (IScalar.hcast .U64 i)
  let i2 ← Array.index_usize v 1#usize
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← pingo.params.L
  let i5 ← pingo.params.K
  let shape ← gauss.Shape.new (i1, 1#u64) (i3, 1#u64) i4 i5
  let i6 ← 1#u64 <<< 40#i32
  let i7 ← lift (IScalar.hcast .U64 pingo.params.Q)
  let i8 ← i7 - 1#u64
  let i9 ← i8 >>> cell
  let i10 ← i6 / i9
  let inverse ← i10 + 1#u64
  let r ← pingo.round.Rounder.new
  ok { variances := v, inverse, shape, rounder := r }

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop body 3:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop0_loop0_loop0.body
  (turn : Std.Usize) (words : Slice (Array Std.U64 4#usize)) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some w =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        blocks
    let i ← pingo.stream.LANES * turn
    let i1 ← i + l
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 136#usize)) v i1
    let i2 ← 8#usize * w
    let i3 ← 8#usize * w
    let i4 ← i3 + 8#usize
    let (s, index_mut_back1) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a
        { start := i2, «end» := i4 }
    let a1 ← Slice.index_usize words w
    let i5 ← Array.index_usize a1 l
    let a2 ← lift (core.num.U64.to_le_bytes i5)
    let s1 ← lift (Array.to_slice a2)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a3 := index_mut_back1 s2
    let v1 := index_mut_back a3
    let blocks1 := deref_mut_back v1
    ok (cont (iter1, blocks1))

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop 3:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (turn : Std.Usize) (words : Slice (Array Std.U64 4#usize)) (l : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, blocks1) => nonce.Samplers.draw_loop0_loop0_loop0_loop0.body
      turn words l iter1 blocks1)
    (iter, blocks)

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop body 2:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop0_loop0.body
  (turn : Std.Usize) (words : Slice (Array Std.U64 4#usize))
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some l =>
    let blocks1 ←
      nonce.Samplers.draw_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := pingo.stream.WORDS } blocks turn words l
    ok (cont (iter1, blocks1))

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop 2:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (turn : Std.Usize) (words : Slice (Array Std.U64 4#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, blocks1) => nonce.Samplers.draw_loop0_loop0_loop0.body turn
      words iter1 blocks1)
    (iter, blocks)

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop body 1:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (four : pingo.stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize))) × pingo.stream.Four)
    (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some turn =>
    let (words, four1) ← pingo.stream.Four.block four
    let blocks1 ←
      nonce.Samplers.draw_loop0_loop0_loop0
        { start := 0#usize, «end» := pingo.stream.LANES } blocks turn words
    ok (cont (iter1, blocks1, four1))

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop 1:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (four : pingo.stream.Four) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, blocks1, four1) => nonce.Samplers.draw_loop0_loop0.body iter1
      blocks1 four1)
    (iter, blocks, four)

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop body 5:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop1_loop0.body
  (small : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
        small
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v j
    let i1 ← Array.index_usize a i
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) v1 j
    let i2 ← lift (IScalar.cast .I64 i1)
    let a2 ← Array.update a1 i i2
    let v2 := index_mut_back a2
    let z := deref_mut_back v2
    ok (cont (iter1, z))

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop 5:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (small : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  (j : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, out1) => nonce.Samplers.draw_loop0_loop1_loop0.body small j
      iter1 out1)
    (iter, out)

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop body 4:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop1.body
  (small : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let out1 ←
      nonce.Samplers.draw_loop0_loop1_loop0
        { start := 0#usize, «end» := 256#usize } small out j
    ok (cont (iter1, out1))

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop 4:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.Samplers.draw_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (small : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, out1) => nonce.Samplers.draw_loop0_loop1.body small iter1
      out1)
    (iter, out)

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop body 0:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.Samplers.draw_loop0.body
  (s : gauss.Shape) (r : glaze.draw.Draw)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (small : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.U8 136#usize))) × (zeroize.Zeroizing (alloc.vec.Vec (Array
    Std.I32 256#usize)))) ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64
    256#usize))) × glaze.draw.Draw))
  := do
  let (z, r1) ← nonce.secret r
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let four ← pingo.stream.Four.private (Rust.toStr "pingo/sample") a
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks
  let i := alloc.vec.Vec.len v
  let i1 ← i / pingo.stream.LANES
  let blocks1 ←
    nonce.Samplers.draw_loop0_loop0 { start := 0#usize, «end» := i1 } blocks
      four
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) small
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let i2 ← pingo.params.L
  let ((one, two), split_at_mut_back) ← core.slice.Slice.split_at_mut s1 i2
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks1
  let s2 := alloc.vec.Vec.deref v2
  let (good, one1, two1) ← gauss.Shape.sample s s2 one two
  let b ← ct.open core.core.marker.CopyBool good
  if b
  then
    let a1 := Array.repeat 256#usize 0#i64
    let i3 ← pingo.params.L
    let i4 ← pingo.params.K
    let i5 ← i3 + i4
    let v3 ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
        a1 i5
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) v3
    let i6 ← pingo.params.L
    let i7 ← pingo.params.K
    let i8 ← i6 + i7
    let s3 := split_at_mut_back (one1, two1)
    let v4 := deref_mut_back1 s3
    let small1 := deref_mut_back v4
    let out1 ←
      nonce.Samplers.draw_loop0_loop1 { start := 0#usize, «end» := i8 } small1
        out
    ok (done (out1, r1))
  else
    let s3 := split_at_mut_back (one1, two1)
    let v3 := deref_mut_back1 s3
    let small1 := deref_mut_back v3
    ok (cont (r1, blocks1, small1))

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]: loop 0:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.Samplers.draw_loop0
  (s : gauss.Shape) (r : glaze.draw.Draw)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (small : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
    glaze.draw.Draw)
  := do
  loop
    (fun (r1, blocks1, small1) => nonce.Samplers.draw_loop0.body s r1 blocks1
      small1)
    (r, blocks, small)

/-- [glaze_helped::nonce::{glaze_helped::nonce::Samplers}::draw]:
    Source: 'glaze/helped/src/nonce.rs' -/
def _root_.glaze_helped.nonce.Samplers.draw
  (self : nonce.Samplers) (r : glaze.draw.Draw) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) ×
    glaze.draw.Draw)
  := do
  let a := Array.repeat 136#usize 0#u8
  let i ← gauss.Shape.blocks self.shape
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      i
  let blocks ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 136#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) v
  let a1 := Array.repeat 256#usize 0#i32
  let i1 ← pingo.params.L
  let i2 ← pingo.params.K
  let i3 ← i1 + i2
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 i3
  let small ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  nonce.Samplers.draw_loop0 self.shape r blocks small

/-- [glaze_helped::nonce::cells]: loop body 1:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.cells_loop0_loop0.body
  (inverse : Std.U64) (w : Slice (Array Std.U32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.U16 256#usize)) (top : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U16
    256#usize)) × Bool) ((Slice (Array Std.U16 256#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, top))
  | some i =>
    let a ← Slice.index_usize w j
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← pingo.params.Q - 1#i64
    let a1 ← Slice.index_usize w j
    let i4 ← Array.index_usize a1 i
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← i5 * inverse
    let i7 ← i6 >>> 40#i32
    let (a2, index_mut_back) ← Slice.index_mut_usize out j
    let i8 ← lift (UScalar.cast .U16 i7)
    let a3 ← Array.update a2 i i8
    let s := index_mut_back a3
    ok (cont (iter1, s, top || (i2 = i3)))

/-- [glaze_helped::nonce::cells]: loop 1:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.cells_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (inverse : Std.U64)
  (w : Slice (Array Std.U32 256#usize)) (out : Slice (Array Std.U16 256#usize))
  (top : Bool) (j : Std.Usize) :
  Result ((Slice (Array Std.U16 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, top1) => nonce.cells_loop0_loop0.body inverse w j iter1
      out1 top1)
    (iter, out, top)

/-- [glaze_helped::nonce::cells]: loop body 0:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.cells_loop0.body
  (inverse : Std.U64) (w : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : Slice (Array Std.U16 256#usize)) (top : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U16
    256#usize)) × Bool) (Bool × (Slice (Array Std.U16 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, out))
  | some j =>
    let (out1, top1) ←
      nonce.cells_loop0_loop0 { start := 0#usize, «end» := 256#usize } inverse
        w out top j
    ok (cont (iter1, out1, top1))

/-- [glaze_helped::nonce::cells]: loop 0:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.cells_loop0
  (iter : core.ops.range.Range Std.Usize) (inverse : Std.U64)
  (w : Slice (Array Std.U32 256#usize)) (out : Slice (Array Std.U16 256#usize))
  (top : Bool) :
  Result (Bool × (Slice (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, out1, top1) => nonce.cells_loop0.body inverse w iter1 out1
      top1)
    (iter, out, top)

/-- [glaze_helped::nonce::cells]:
    Source: 'glaze/helped/src/nonce.rs' -/
def _root_.glaze_helped.nonce.cells
  (inverse : Std.U64) (w : Slice (Array Std.U32 256#usize))
  (out : Slice (Array Std.U16 256#usize)) :
  Result (Bool × (Slice (Array Std.U16 256#usize)))
  := do
  let i ← pingo.params.K
  nonce.cells_loop0 { start := 0#usize, «end» := i } inverse w out false

/-- [glaze_helped::nonce::build]: loop body 0:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.nonce.build_loop.body
  (s : nonce.Samplers) («public» : glaze.fips.Public)
  (shape : pingo.shape.Shape) (g0 : Slice Std.I128) (r : glaze.draw.Draw) :
  Result (ControlFlow glaze.draw.Draw (glaze.draw.Draw × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.U16 256#usize))))
  := do
  let (z, r1) ← nonce.Samplers.draw s r
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) z
  let s1 := alloc.vec.Vec.deref v
  let c ← pingo.nonce.centres shape s.variances g0 s1
  let a := Array.repeat 256#usize 0#i64
  let i ← pingo.params.L
  let i1 ← pingo.params.K
  let i2 ← i + i1
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i2
  let a1 := Array.repeat 256#usize 0#u16
  let i3 ← pingo.params.K
  let v2 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU16)
      a1 i3
  let (z1, r2) ← nonce.secret r1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes))) c
  let s2 := alloc.vec.Vec.deref v3
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v1)
  let s4 ← pingo.round.Rounder.impl.all s.rounder a2 s2 s3
  let v4 := deref_mut_back s4
  let s5 := alloc.vec.Vec.deref v4
  let w ← glaze.fips.Public.image «public» s5
  let s6 := alloc.vec.Vec.deref w
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (top, s8) ← nonce.cells s.inverse s6 s7
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w
  let b ← ct.open core.core.marker.CopyBool top
  if b
  then ok (cont r2)
  else let v5 := deref_mut_back1 s8
       ok (done (r2, v4, v5))

/-- [glaze_helped::nonce::build]: loop 0:
    Source: 'glaze/helped/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze_helped.nonce.build_loop
  (r : glaze.draw.Draw) (s : nonce.Samplers) («public» : glaze.fips.Public)
  (shape : pingo.shape.Shape) (g0 : Slice Std.I128) :
  Result (glaze.draw.Draw × (alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun r1 => nonce.build_loop.body s «public» shape g0 r1)
    r

/-- [glaze_helped::nonce::build]:
    Source: 'glaze/helped/src/nonce.rs' -/
def _root_.glaze_helped.nonce.build
  (r : glaze.draw.Draw) (s : nonce.Samplers) («public» : glaze.fips.Public)
  (shape : pingo.shape.Shape) (g0 : Slice Std.I128) :
  Result (glaze.nonce.Nonce × glaze.draw.Draw)
  := do
  let (r1, v, v1) ← nonce.build_loop r s «public» shape g0
  ok ({ y := v, cells := v1 }, r1)

end glaze_helped
