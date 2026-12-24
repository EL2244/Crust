-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Params
import Rust.Pingo.Funs.Round
import Rust.Pingo.Funs.Shape
import Rust.Pingo.Funs.Stream
import Rust.Pingo.Funs.Wide
import Rust.Pingo.Funs.ZeroizeSrcLib
import Rust.Std.Extra.SignedNeg
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::nonce::secret]:
    Source: 'glaze/shared/src/nonce.rs' -/
def _root_.pingo.nonce.secret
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

/-- [pingo::nonce::{pingo::nonce::Samplers}::new]:
    Source: 'glaze/shared/src/nonce.rs' -/
def _root_.pingo.nonce.Samplers.new (row : params.Row) : Result nonce.Samplers := do
  let v ← shape.variances row
  let i ← Array.index_usize v 0#usize
  let i1 ← lift (IScalar.hcast .U64 i)
  let i2 ← Array.index_usize v 1#usize
  let i3 ← lift (IScalar.hcast .U64 i2)
  let i4 ← params.L
  let i5 ← params.K
  let shape1 ← gauss.Shape.new (i1, 1#u64) (i3, 1#u64) i4 i5
  let r ← round.Rounder.new
  ok { variances := v, shape := shape1, rounder := r }

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop body 3:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.Samplers.draw_loop0_loop0_loop0_loop0.body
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
    let i ← stream.LANES * turn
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

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop 3:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.Samplers.draw_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (turn : Std.Usize) (words : Slice (Array Std.U64 4#usize)) (l : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, blocks1) => nonce.Samplers.draw_loop0_loop0_loop0_loop0.body
      turn words l iter1 blocks1)
    (iter, blocks)

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop body 2:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.Samplers.draw_loop0_loop0_loop0.body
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
        { start := 0#usize, «end» := stream.WORDS } blocks turn words l
    ok (cont (iter1, blocks1))

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop 2:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.Samplers.draw_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (turn : Std.Usize) (words : Slice (Array Std.U64 4#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, blocks1) => nonce.Samplers.draw_loop0_loop0_loop0.body turn
      words iter1 blocks1)
    (iter, blocks)

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop body 1:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.Samplers.draw_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (four : stream.Four) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize))) × stream.Four) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.U8 136#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done blocks)
  | some turn =>
    let (words, four1) ← stream.Four.block four
    let blocks1 ←
      nonce.Samplers.draw_loop0_loop0_loop0
        { start := 0#usize, «end» := stream.LANES } blocks turn words
    ok (cont (iter1, blocks1, four1))

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop 1:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.Samplers.draw_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (blocks : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  (four : stream.Four) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, blocks1, four1) => nonce.Samplers.draw_loop0_loop0.body iter1
      blocks1 four1)
    (iter, blocks, four)

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop body 5:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.Samplers.draw_loop0_loop1_loop0.body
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

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop 5:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.Samplers.draw_loop0_loop1_loop0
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

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop body 4:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.Samplers.draw_loop0_loop1.body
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

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop 4:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.Samplers.draw_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (small : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I32 256#usize)))
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, out1) => nonce.Samplers.draw_loop0_loop1.body small iter1
      out1)
    (iter, out)

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop body 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.Samplers.draw_loop0.body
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
  let four ← stream.Four.private (Rust.toStr "pingo/sample") a
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 136#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) blocks
  let i := alloc.vec.Vec.len v
  let i1 ← i / stream.LANES
  let blocks1 ←
    nonce.Samplers.draw_loop0_loop0 { start := 0#usize, «end» := i1 } blocks
      four
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))) small
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let i2 ← params.L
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
    let i3 ← params.L
    let i4 ← params.K
    let i5 ← i3 + i4
    let v3 ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
        a1 i5
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes))) v3
    let i6 ← params.L
    let i7 ← params.K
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

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]: loop 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.Samplers.draw_loop0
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

/-- [pingo::nonce::{pingo::nonce::Samplers}::draw]:
    Source: 'glaze/shared/src/nonce.rs' -/
def _root_.pingo.nonce.Samplers.draw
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
  let i1 ← params.L
  let i2 ← params.K
  let i3 ← i1 + i2
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 i3
  let small ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  nonce.Samplers.draw_loop0 self.shape r blocks small

/-- [pingo::nonce::PART]
    Source: 'glaze/shared/src/nonce.rs' -/
@[global_simps, irreducible] def _root_.pingo.nonce.PART : Std.U32 := 26#u32

/-- [pingo::nonce::centres]: loop body 1:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop0_loop0.body
  (s : shape.Shape) (n0 : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sum : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I64 256#usize))) (shape.Shape × (zeroize.Zeroizing (Array
    Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, sum))
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) s.rest j
    let a1 ← glaze.ring.adjoint_int a
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a1
    let a2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) z
    let a3 ← Slice.index_usize n0 j
    let (a4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sum
    let a5 ← wide.add_small a2 a3 a4
    let sum1 := deref_mut_back a5
    ok (cont (iter1, sum1))

/-- [pingo::nonce::centres]: loop 1:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : shape.Shape)
  (n0 : Slice (Array Std.I64 256#usize))
  (sum : zeroize.Zeroizing (Array Std.I64 256#usize)) :
  Result (shape.Shape × (zeroize.Zeroizing (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sum1) => nonce.centres_loop0_loop0.body s n0 iter1 sum1)
    (iter, sum)

/-- [pingo::nonce::centres]: loop body 2:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop0_loop1.body
  (sum : zeroize.Zeroizing (Array Std.I64 256#usize)) («by» : wide.Divisor)
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array Std.I128 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.I128 256#usize))) (zeroize.Zeroizing (Array Std.I128
    256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sum
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← i2 <<< 48#i32
    let (high, left) ← wide.Divisor.divide «by» i3
    let i4 ← high <<< 48#i32
    let i5 ← left <<< 48#i32
    let (i6, _) ← wide.Divisor.divide «by» i5
    let i7 ← i4 + i6
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes)) w
    let i8 ← Array.index_usize a1 i
    let i9 ← i8 + i7
    let a2 ← Array.update a1 i i9
    let z := deref_mut_back a2
    ok (cont (iter1, z))

/-- [pingo::nonce::centres]: loop 2:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (w : zeroize.Zeroizing (Array Std.I128 256#usize))
  (sum : zeroize.Zeroizing (Array Std.I64 256#usize)) («by» : wide.Divisor) :
  Result (zeroize.Zeroizing (Array Std.I128 256#usize))
  := do
  loop
    (fun (iter1, w1) => nonce.centres_loop0_loop1.body sum «by» iter1 w1)
    (iter, w)

/-- [pingo::nonce::centres]: loop body 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop0.body
  (v : Array Std.I64 2#usize) (n0 : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize) (s : shape.Shape)
  (w : zeroize.Zeroizing (Array Std.I128 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × shape.Shape ×
    (zeroize.Zeroizing (Array Std.I128 256#usize))) (shape.Shape ×
    (zeroize.Zeroizing (Array Std.I128 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, w))
  | some part =>
    let («from», «to») ←
      if part = 0#usize
      then do
           let i ← params.L
           ok (0#usize, i)
      else
        do
        let i ← params.L
        let i1 ← params.K
        let i2 ← i + i1
        let i3 ← params.L
        ok (i3, i2)
    let a := Array.repeat 256#usize 0#i64
    let sum ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
    let (s1, sum1) ←
      nonce.centres_loop0_loop0 { start := «from», «end» := «to» } s n0 sum
    let i ← Array.index_usize v part
    let i1 ← s1.scale * i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let «by» ← wide.Divisor.new i2
    let w1 ←
      nonce.centres_loop0_loop1 { start := 0#usize, «end» := 256#usize } w sum1
        «by»
    ok (cont (iter1, s1, w1))

/-- [pingo::nonce::centres]: loop 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop0
  (iter : core.ops.range.Range Std.Usize) (s : shape.Shape)
  (v : Array Std.I64 2#usize) (n0 : Slice (Array Std.I64 256#usize))
  (w : zeroize.Zeroizing (Array Std.I128 256#usize)) :
  Result (shape.Shape × (zeroize.Zeroizing (Array Std.I128 256#usize)))
  := do
  loop
    (fun (iter1, s1, w1) => nonce.centres_loop0.body v n0 iter1 s1 w1)
    (iter, s, w)

/-- [pingo::nonce::centres]: loop body 4:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop1_loop0.body
  (i : Std.Usize) (x : Std.I128) (iter : core.ops.range.Range Std.Usize)
  (p : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I64 4#usize) 512#usize))) (zeroize.Zeroizing (Array
    (Array Std.I64 4#usize) 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some a =>
    let i1 ← lift (UScalar.cast .U32 a)
    let i2 ← nonce.PART * i1
    let i3 ← x >>> i2
    let part ← lift (IScalar.cast .I64 i3)
    let part1 ←
      if a < 3#usize
      then
        do
        let i4 ← 1#i64 <<< nonce.PART
        let i5 ← i4 - 1#i64
        ok (part &&& i5)
      else ok part
    let (a1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 512#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) p
    let i4 ← 255#usize - i
    let (a2, index_mut_back) ← Array.index_mut_usize a1 i4
    let a3 ← Array.update a2 a part1
    let a4 := index_mut_back a3
    let p1 := deref_mut_back a4
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 512#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) p1
    let i5 ← 255#usize - i
    let a6 ← Array.index_usize a5 i5
    let i6 ← Array.index_usize a6 a
    let i7 ← core.num.I64.wrapping_neg i6
    let (a7, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 512#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) p1
    let i8 ← 511#usize - i
    let (a8, index_mut_back1) ← Array.index_mut_usize a7 i8
    let a9 ← Array.update a8 a i7
    let a10 := index_mut_back1 a9
    let z := deref_mut_back1 a10
    ok (cont (iter1, z))

/-- [pingo::nonce::centres]: loop 4:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (p : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize))
  (i : Std.Usize) (x : Std.I128) :
  Result (zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize))
  := do
  loop
    (fun (iter1, p1) => nonce.centres_loop1_loop0.body i x iter1 p1)
    (iter, p)

/-- [pingo::nonce::centres]: loop body 3:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop1.body
  (head : zeroize.Zeroizing (alloc.vec.Vec wide.Wide))
  (tail : zeroize.Zeroizing (alloc.vec.Vec wide.Wide))
  (iter : core.ops.range.Range Std.Usize)
  (p : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array (Array Std.I64 4#usize) 512#usize))) (zeroize.Zeroizing (Array
    (Array Std.I64 4#usize) 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize wide.Wide.Insts.ZeroizeZeroize)
        head
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wide.Wide) v i
    let w1 ← wide.Wide.up w 16#u32
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize wide.Wide.Insts.ZeroizeZeroize)
        tail
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wide.Wide) v1
        i
    let w3 ← wide.Wide.minus w1 w2
    let x ← wide.Wide.down w3 112#u32
    let p1 ←
      nonce.centres_loop1_loop0 { start := 0#usize, «end» := 4#usize } p i x
    ok (cont (iter1, p1))

/-- [pingo::nonce::centres]: loop 3:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop1
  (iter : core.ops.range.Range Std.Usize)
  (head : zeroize.Zeroizing (alloc.vec.Vec wide.Wide))
  (tail : zeroize.Zeroizing (alloc.vec.Vec wide.Wide))
  (p : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize)) :
  Result (zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize))
  := do
  loop
    (fun (iter1, p1) => nonce.centres_loop1.body head tail iter1 p1)
    (iter, p)

/-- [pingo::nonce::centres]: loop body 7:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop2_loop0_loop0.body
  (sums : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 256#usize))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (x : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 256#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let a2 ← Array.index_usize a1 i
    let i1 ← Array.index_usize a2 a
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← lift (UScalar.cast .U32 a)
    let i4 ← nonce.PART * i3
    let i5 ← i2 <<< i4
    let x1 ← lift (core.num.I128.wrapping_add x i5)
    ok (cont (iter1, x1))

/-- [pingo::nonce::centres]: loop 7:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop2_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 256#usize))
  (i : Std.Usize) (x : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, x1) => nonce.centres_loop2_loop0_loop0.body sums i iter1 x1)
    (iter, x)

/-- [pingo::nonce::centres]: loop body 6:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop2_loop0.body
  (n0 : Slice (Array Std.I64 256#usize)) («by» : wide.Divisor)
  (sums : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 256#usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I128 256#usize)))) (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I128 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let x ←
      nonce.centres_loop2_loop0_loop0 { start := 0#usize, «end» := 4#usize }
        sums i 0#i128
    let a ← Slice.index_usize n0 j
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← i2 <<< 64#i32
    let i4 ← x >>> 16#i32
    let (i5, _) ← wide.Divisor.divide «by» i4
    let i6 ← lift (core.num.I128.wrapping_add i3 i5)
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)))
        out
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I128 256#usize)) v j
    let a2 ← Array.update a1 i i6
    let v1 := index_mut_back a2
    let z := deref_mut_back v1
    ok (cont (iter1, z))

/-- [pingo::nonce::centres]: loop 6:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (n0 : Slice (Array Std.I64 256#usize)) («by» : wide.Divisor)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  (sums : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 256#usize))
  (j : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  := do
  loop
    (fun (iter1, out1) => nonce.centres_loop2_loop0.body n0 «by» sums j iter1
      out1)
    (iter, out)

/-- [pingo::nonce::centres]: loop body 5:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.centres_loop2.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (n0 : Slice (Array Std.I64 256#usize))
  (p : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize))
  («by» : wide.Divisor) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  (sums : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array Std.I128 256#usize))) × (zeroize.Zeroizing (Array
    (Array Std.I64 4#usize) 256#usize))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array Std.I128 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 512#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) p
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 256#usize (Array.Insts.ZeroizeZeroize
        4#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let a3 ← wide.four_small a a1 a2
    let sums1 := deref_mut_back a3
    let out1 ←
      nonce.centres_loop2_loop0 { start := 0#usize, «end» := 256#usize } n0
        «by» out sums1 j
    ok (cont (iter1, out1, sums1))

/-- [pingo::nonce::centres]: loop 5:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.centres_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (n0 : Slice (Array Std.I64 256#usize))
  (p : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 512#usize))
  («by» : wide.Divisor)
  (out : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  (sums : zeroize.Zeroizing (Array (Array Std.I64 4#usize) 256#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  := do
  loop
    (fun (iter1, out1, sums1) => nonce.centres_loop2.body v n0 p «by» iter1
      out1 sums1)
    (iter, out, sums)

/-- [pingo::nonce::centres]:
    Source: 'glaze/shared/src/nonce.rs' -/
def _root_.pingo.nonce.centres
  (s : shape.Shape) (v : Array Std.I64 2#usize) (g0 : Slice Std.I128)
  (n0 : Slice (Array Std.I64 256#usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array Std.I128 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#i128
  let w ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) a
  let (s1, w1) ←
    nonce.centres_loop0 { start := 0#usize, «end» := 2#usize } s v n0 w
  let s2 ← lift (Array.to_slice s1.inverse)
  let v1 ← wide.long s2 g0
  let head ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      wide.Wide.Insts.ZeroizeZeroize) v1
  let s3 ← lift (Array.to_slice s1.phi)
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) w1
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.I128)) a1 ()
  let v2 ← wide.long s3 s4
  let tail ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      wide.Wide.Insts.ZeroizeZeroize) v2
  let a2 := Array.repeat 4#usize 0#i64
  let a3 := Array.repeat 512#usize a2
  let p ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 512#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) a3
  let p1 ←
    nonce.centres_loop1 { start := 0#usize, «end» := 256#usize } head tail p
  let i ← lift (IScalar.hcast .U64 s1.scale)
  let «by» ← wide.Divisor.new i
  let a4 := Array.repeat 256#usize 0#i128
  let i1 ← params.L
  let i2 ← params.K
  let i3 ← i1 + i2
  let v3 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI128)
      a4 i3
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I128.Insts.ZeroizeDefaultIsZeroes))) v3
  let a5 := Array.repeat 4#usize 0#i64
  let a6 := Array.repeat 256#usize a5
  let sums ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 256#usize
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) a6
  let i4 ← params.L
  let i5 ← params.K
  let i6 ← i4 + i5
  nonce.centres_loop2 { start := 0#usize, «end» := i6 } s1.rest n0 p1 «by» out
    sums

/-- [pingo::nonce::cell::INVERSE]
    Source: 'glaze/shared/src/nonce.rs' -/
@[global_simps, irreducible]
def _root_.pingo.nonce.cell.INVERSE : Result Std.U64 := do
  let i ← 1#u64 <<< 40#i32
  let i1 ← lift (IScalar.hcast .U64 params.CELL)
  let i2 ← i / i1
  i2 + 1#u64

/-- [pingo::nonce::cell]:
    Source: 'glaze/shared/src/nonce.rs' -/
def _root_.pingo.nonce.cell (w : Std.U32) : Result Std.U16 := do
  let i ← lift (UScalar.cast .U64 w)
  let i1 ← nonce.cell.INVERSE
  let i2 ← i * i1
  let i3 ← i2 >>> 40#i32
  ok (UScalar.cast .U16 i3)

/-- [pingo::nonce::cells]: loop body 1:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.cells_loop0_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (j : Std.Usize)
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
    let i3 ← params.Q - 1#i64
    let a1 ← Slice.index_usize w j
    let i4 ← Array.index_usize a1 i
    let i5 ← nonce.cell i4
    let (a2, index_mut_back) ← Slice.index_mut_usize out j
    let a3 ← Array.update a2 i i5
    let s := index_mut_back a3
    ok (cont (iter1, s, top || (i2 = i3)))

/-- [pingo::nonce::cells]: loop 1:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.cells_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (out : Slice (Array Std.U16 256#usize)) (top : Bool) (j : Std.Usize) :
  Result ((Slice (Array Std.U16 256#usize)) × Bool)
  := do
  loop
    (fun (iter1, out1, top1) => nonce.cells_loop0_loop0.body w j iter1 out1
      top1)
    (iter, out, top)

/-- [pingo::nonce::cells]: loop body 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.cells_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (iter : core.ops.range.Range Std.Usize)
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
      nonce.cells_loop0_loop0 { start := 0#usize, «end» := 256#usize } w out
        top j
    ok (cont (iter1, out1, top1))

/-- [pingo::nonce::cells]: loop 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.cells_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (out : Slice (Array Std.U16 256#usize)) (top : Bool) :
  Result (Bool × (Slice (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, out1, top1) => nonce.cells_loop0.body w iter1 out1 top1)
    (iter, out, top)

/-- [pingo::nonce::cells]:
    Source: 'glaze/shared/src/nonce.rs' -/
def _root_.pingo.nonce.cells
  (w : Slice (Array Std.U32 256#usize)) (out : Slice (Array Std.U16 256#usize))
  :
  Result (Bool × (Slice (Array Std.U16 256#usize)))
  := do
  let i ← params.K
  nonce.cells_loop0 { start := 0#usize, «end» := i } w out false

/-- [pingo::nonce::build]: loop body 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop_body]
def _root_.pingo.nonce.build_loop.body
  (p : glaze.fips.Public) (t : key.Turn) (g0 : Slice Std.I128)
  (s : nonce.Samplers) (r : glaze.draw.Draw) :
  Result (ControlFlow glaze.draw.Draw (glaze.draw.Draw × (alloc.vec.Vec (Array
    Std.I64 256#usize)) × (alloc.vec.Vec (Array Std.U16 256#usize))))
  := do
  let (z, r1) ← nonce.Samplers.draw s r
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))) z
  let s1 := alloc.vec.Vec.deref v
  let c ← nonce.centres t.shape s.variances g0 s1
  let a := Array.repeat 256#usize 0#i64
  let i ← params.L
  let i1 ← params.K
  let i2 ← i + i1
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i2
  let a1 := Array.repeat 256#usize 0#u16
  let i3 ← params.K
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
  let s4 ← round.Rounder.impl.all s.rounder a2 s2 s3
  let v4 := deref_mut_back s4
  let s5 := alloc.vec.Vec.deref v4
  let w ← glaze.fips.Public.image p s5
  let s6 := alloc.vec.Vec.deref w
  let (s7, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (top, s8) ← nonce.cells s6 s7
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w
  let b ← ct.open core.core.marker.CopyBool top
  if b
  then ok (cont r2)
  else let v5 := deref_mut_back1 s8
       ok (done (r2, v4, v5))

/-- [pingo::nonce::build]: loop 0:
    Source: 'glaze/shared/src/nonce.rs' -/
@[rust_loop]
def _root_.pingo.nonce.build_loop
  (r : glaze.draw.Draw) (p : glaze.fips.Public) (t : key.Turn)
  (g0 : Slice Std.I128) (s : nonce.Samplers) :
  Result (glaze.draw.Draw × (alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun r1 => nonce.build_loop.body p t g0 s r1)
    r

/-- [pingo::nonce::build]:
    Source: 'glaze/shared/src/nonce.rs' -/
def _root_.pingo.nonce.build
  (r : glaze.draw.Draw) (g : key.Group) (t : key.Turn) (g0 : Slice Std.I128) :
  Result (glaze.nonce.Nonce × glaze.draw.Draw)
  := do
  let (r1, v, v1) ← nonce.build_loop r g.public t g0 g.samplers
  ok ({ y := v, cells := v1 }, r1)

end pingo
