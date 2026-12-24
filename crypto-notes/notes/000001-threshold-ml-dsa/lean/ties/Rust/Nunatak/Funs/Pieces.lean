-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.Adder
import Rust.Nunatak.Funs.Params
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::expand]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.NoncePiece.expand
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result pieces.NoncePiece
  := do
  let (y, dither) ← hash.nonce_piece key sid number
  ok { y, dither }

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::x]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.NoncePiece.x
  (self : pieces.NoncePiece) (i : Std.Usize) : Result Std.U64 := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) 
      self.y i
  let i2 ← lift (UScalar.cast .U64 i1)
  let i3 ← 8#u64 * i2
  let i4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
      self.dither i
  let i5 ← lift (UScalar.cast .U64 i4)
  i3 + i5

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::indices]: loop body 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.NoncePiece.indices_loop.body
  (self : pieces.NoncePiece) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← pieces.NoncePiece.x self i
    let i2 ← adder.index adder.Side.Nonce i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::indices]: loop 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.NoncePiece.indices_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.NoncePiece)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pieces.NoncePiece.indices_loop.body self iter1 out1)
    (iter, out)

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::indices]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.NoncePiece.indices
  (self : pieces.NoncePiece) : Result (alloc.vec.Vec Std.U32) := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  pieces.NoncePiece.indices_loop
    { start := 0#usize, «end» := params.NONCE_LEN } self out

/-- [nunatak::pieces::{impl core::ops::drop::Drop for nunatak::pieces::NoncePiece}::drop]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.NoncePiece.Insts.CoreOpsDropDrop.drop
  (self : pieces.NoncePiece) : Result pieces.NoncePiece := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.y
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.dither
  ok { y := v, dither := v1 }

/-- [nunatak::pieces::commit_x]: loop body 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.commit_x_loop.body
  (w : Slice Std.U32) (dither2 : Slice Std.U8) (modulus : Std.U64)
  (shift : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize w i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 16#u64 * i2
    let i4 ← Slice.index_usize dither2 i
    let i5 ← lift (UScalar.cast .U64 i4)
    let i6 ← i3 + i5
    let x ← i6 + shift
    let i7 ← modulus - 1#u64
    let i8 ← lift (core.num.U64.wrapping_sub i7 x)
    let i9 ← i8 >>> 63#i32
    let «over» ← lift (i9 &&& 1#u64)
    let i10 ← lift (core.num.U64.wrapping_mul «over» modulus)
    let i11 ← lift (core.num.U64.wrapping_sub x i10)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i11
    ok (cont (iter1, out1))

/-- [nunatak::pieces::commit_x]: loop 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.commit_x_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice Std.U32)
  (dither2 : Slice Std.U8) (modulus : Std.U64) (shift : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => pieces.commit_x_loop.body w dither2 modulus shift
      iter1 out1)
    (iter, out)

/-- [nunatak::pieces::commit_x]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.commit_x
  (w : Slice Std.U32) (dither2 : Slice Std.U8) (common : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let modulus ← 16#u64 * i
  let shift ←
    if common
    then do
         let i1 ← lift (UScalar.cast .U64 params.G)
         8#u64 * i1
    else ok 0#u64
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 params.COMMIT_LEN
  pieces.commit_x_loop { start := 0#usize, «end» := params.COMMIT_LEN } w
    dither2 modulus shift out

/-- [nunatak::pieces::polys]: loop body 1:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.polys_loop0_loop0.body
  (v : Slice Std.U32) (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize v i1
    let (a, index_mut_back) ← Array.index_mut_usize out p
    let a1 ← Array.update a j i2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak::pieces::polys]: loop 1:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.polys_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) (p : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => pieces.polys_loop0_loop0.body v p iter1 out1)
    (iter, out)

/-- [nunatak::pieces::polys]: loop body 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.polys_loop0.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let out1 ←
      pieces.polys_loop0_loop0 { start := 0#usize, «end» := 256#usize } v out p
    ok (cont (iter1, out1))

/-- [nunatak::pieces::polys]: loop 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.polys_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, out1) => pieces.polys_loop0.body v iter1 out1)
    (iter, out)

/-- [nunatak::pieces::polys]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.polys
  (v : Slice Std.U32) (n : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a
  pieces.polys_loop0 { start := 0#usize, «end» := n } v out

/-- [nunatak::pieces::commitment]: loop body 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.commitment_loop0.body
  (nonce : pieces.NoncePiece) (attempt : pieces.AttemptPiece)
  (iter : core.ops.range.Range Std.Usize) (rounding : Option (Slice Std.U8))
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Slice
    Std.U8)) × (alloc.vec.Vec Std.U32)) (pieces.AttemptPiece × (alloc.vec.Vec
    Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempt, v))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        nonce.y i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        attempt.mask i
    let i3 ← mldsa.ring.from_signed i2
    let i4 ← mldsa.ring.sub i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i
    match rounding with
    | none => let v1 := index_mut_back i4
              ok (cont (iter1, none, v1))
    | some g =>
      let v1 := index_mut_back i4
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
          i
      let i6 ← 2#u32 * params.G
      let i7 ← Slice.index_usize g i
      let i8 ← lift (UScalar.cast .U32 i7)
      let i9 ← mldsa.ring.mul i6 i8
      let i10 ← mldsa.ring.add i9 params.G
      let i11 ← mldsa.ring.sub i5 i10
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          v1 i
      let v2 := index_mut_back1 i11
      ok (cont (iter1, rounding, v2))

/-- [nunatak::pieces::commitment]: loop 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.commitment_loop0
  (iter : core.ops.range.Range Std.Usize) (nonce : pieces.NoncePiece)
  (attempt : pieces.AttemptPiece) (rounding : Option (Slice Std.U8))
  (v : alloc.vec.Vec Std.U32) :
  Result (pieces.AttemptPiece × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, rounding1, v1) => pieces.commitment_loop0.body nonce attempt
      iter1 rounding1 v1)
    (iter, rounding, v)

/-- [nunatak::pieces::commitment]: loop body 2:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.commitment_loop1_loop0.body
  (attempt : pieces.AttemptPiece) (w : Array (Array Std.U32 256#usize) 6#usize)
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (pieces.AttemptPiece × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (attempt, out))
  | some j =>
    let a ← Array.index_usize w p
    let i ← Array.index_usize a j
    let i1 ← 256#usize * p
    let i2 ← i1 + j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        attempt.mask2 i2
    let i4 ← mldsa.ring.from_signed i3
    let i5 ← mldsa.ring.add i i4
    let i6 ← 256#usize * p
    let i7 ← i6 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i7
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [nunatak::pieces::commitment]: loop 2:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.commitment_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (attempt : pieces.AttemptPiece)
  (w : Array (Array Std.U32 256#usize) 6#usize) (out : alloc.vec.Vec Std.U32)
  (p : Std.Usize) :
  Result (pieces.AttemptPiece × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => pieces.commitment_loop1_loop0.body attempt w p iter1
      out1)
    (iter, out)

/-- [nunatak::pieces::commitment]: loop body 1:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.commitment_loop1.body
  (w : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (attempt : pieces.AttemptPiece)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pieces.AttemptPiece ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let (attempt1, out1) ←
      pieces.commitment_loop1_loop0 { start := 0#usize, «end» := 256#usize }
        attempt w out p
    ok (cont (iter1, attempt1, out1))

/-- [nunatak::pieces::commitment]: loop 1:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.commitment_loop1
  (iter : core.ops.range.Range Std.Usize) (attempt : pieces.AttemptPiece)
  (w : Array (Array Std.U32 256#usize) 6#usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, attempt1, out1) => pieces.commitment_loop1.body w iter1
      attempt1 out1)
    (iter, attempt, out)

/-- [nunatak::pieces::commitment]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.commitment
  (a : mldsa.ring.Matrix) (nonce : pieces.NoncePiece)
  (attempt : pieces.AttemptPiece) (rounding : Option (Slice Std.U8)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let (attempt1, v1) ←
    pieces.commitment_loop0 { start := 0#usize, «end» := params.NONCE_LEN }
      nonce attempt rounding v
  let s := alloc.vec.Vec.deref v1
  let input ← pieces.polys s params.L
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) v1
  let a1 := Array.repeat 256#usize 0#u32
  let w := Array.repeat 6#usize a1
  let s1 ← lift (Array.to_slice input)
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let s3 ← mldsa.ring.Matrix.times a s1 s2
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) input
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let w1 := to_slice_mut_back s3
  let out1 ←
    pieces.commitment_loop1 { start := 0#usize, «end» := params.K } attempt1 w1
      out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w1
  ok out1

/-- [nunatak::pieces::{nunatak::pieces::AttemptPiece}::expand]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.AttemptPiece.expand
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result pieces.AttemptPiece
  := do
  let (mask, mask2, dither2) ← hash.attempt_piece key sid number
  ok { mask, mask2, dither2 }

/-- [nunatak::pieces::{impl core::ops::drop::Drop for nunatak::pieces::AttemptPiece}::drop]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.AttemptPiece.Insts.CoreOpsDropDrop.drop
  (self : pieces.AttemptPiece) : Result pieces.AttemptPiece := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.mask
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.mask2
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.dither2
  ok { mask := v, mask2 := v1, dither2 := v2 }

/-- [nunatak::pieces::commit_indices]: loop body 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.commit_indices_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (eta : Option (Slice Std.U8)) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Slice
    Std.U8)) × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← adder.index adder.Side.Commit i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    match eta with
    | none => let out1 := index_mut_back i2
              ok (cont (iter1, none, out1))
    | some e =>
      let out1 := index_mut_back i2
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out1 i
      let i4 ← Slice.index_usize e i
      let i5 ← lift (UScalar.cast .U32 i4)
      let i6 ← i5 <<< 14#i32
      let i7 ← lift (core.num.U32.wrapping_add i3 i6)
      let i8 ← 1#u32 <<< 18#i32
      let i9 ← i8 - 1#u32
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out1 i
      let i10 ← lift (i7 &&& i9)
      let out2 := index_mut_back1 i10
      ok (cont (iter1, eta, out2))

/-- [nunatak::pieces::commit_indices]: loop 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.commit_indices_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (eta : Option (Slice Std.U8)) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, eta1, out1) => pieces.commit_indices_loop.body x iter1 eta1
      out1)
    (iter, eta, out)

/-- [nunatak::pieces::commit_indices]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.commit_indices
  (x : Slice Std.U64) (eta : Option (Slice Std.U8)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len x
  pieces.commit_indices_loop { start := 0#usize, «end» := i1 } x eta out

/-- [nunatak::pieces::eta]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.eta
  (key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (number : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  hash.eta key sid number

/-- [nunatak::pieces::commit_xi]: loop body 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.commit_xi_loop.body
  (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← mldsa.ring.reduce i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak::pieces::commit_xi]: loop 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.commit_xi_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pieces.commit_xi_loop.body x iter1 out1)
    (iter, out)

/-- [nunatak::pieces::commit_xi]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.commit_xi (x : Slice Std.U64) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len x
  pieces.commit_xi_loop { start := 0#usize, «end» := i1 } x out

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::xi]: loop body 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak.pieces.NoncePiece.xi_loop.body
  (self : pieces.NoncePiece) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← pieces.NoncePiece.x self i
    let i2 ← mldsa.ring.reduce i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::xi]: loop 0:
    Source: 'nunatak/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak.pieces.NoncePiece.xi_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.NoncePiece)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pieces.NoncePiece.xi_loop.body self iter1 out1)
    (iter, out)

/-- [nunatak::pieces::{nunatak::pieces::NoncePiece}::xi]:
    Source: 'nunatak/src/pieces.rs' -/
def _root_.nunatak.pieces.NoncePiece.xi
  (self : pieces.NoncePiece) : Result (alloc.vec.Vec Std.U32) := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  pieces.NoncePiece.xi_loop { start := 0#usize, «end» := params.NONCE_LEN }
    self out

/-- Trait implementation: [nunatak::pieces::{impl core::ops::drop::Drop for nunatak::pieces::NoncePiece}]
    Source: 'nunatak/src/pieces.rs' -/
@[reducible]
def _root_.nunatak.pieces.NoncePiece.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  pieces.NoncePiece := {
  drop := pieces.NoncePiece.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::pieces::{impl core::ops::drop::Drop for nunatak::pieces::AttemptPiece}]
    Source: 'nunatak/src/pieces.rs' -/
@[reducible]
def _root_.nunatak.pieces.AttemptPiece.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  pieces.AttemptPiece := {
  drop := pieces.AttemptPiece.Insts.CoreOpsDropDrop.drop
}

end nunatak
