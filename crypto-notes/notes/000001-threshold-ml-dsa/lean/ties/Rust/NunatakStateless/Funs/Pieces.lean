-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
import Rust.NunatakStateless.Ext
import Rust.NunatakStateless.Funs.Params
import Rust.NunatakStateless.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Ext]

/-- [nunatak_stateless::pieces::nonce_polys]: loop body 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.nonce_polys_loop0_loop0.body
  (v : Slice Std.U32) (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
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

/-- [nunatak_stateless::pieces::nonce_polys]: loop 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.nonce_polys_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 7#usize) (p : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, out1) => pieces.nonce_polys_loop0_loop0.body v p iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::nonce_polys]: loop body 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.nonce_polys_loop0.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize)) (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let out1 ←
      pieces.nonce_polys_loop0_loop0 { start := 0#usize, «end» := 256#usize } v
        out p
    ok (cont (iter1, out1))

/-- [nunatak_stateless::pieces::nonce_polys]: loop 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.nonce_polys_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 7#usize) :
  Result (Array (Array Std.U32 256#usize) 7#usize)
  := do
  loop
    (fun (iter1, out1) => pieces.nonce_polys_loop0.body v iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::nonce_polys]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.nonce_polys
  (v : Slice Std.U32) : Result (Array (Array Std.U32 256#usize) 7#usize) := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 7#usize a
  pieces.nonce_polys_loop0 { start := 0#usize, «end» := params.L } v out

/-- [nunatak_stateless::pieces::times_a]: loop body 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.times_a_loop0_loop0.body
  (w : Array (Array Std.U32 256#usize) 8#usize) (p : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ← Array.index_usize w p
    let i ← Array.index_usize a j
    let i1 ← 256#usize * p
    let i2 ← i1 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i2
    let out1 := index_mut_back i
    ok (cont (iter1, out1))

/-- [nunatak_stateless::pieces::times_a]: loop 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.times_a_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize) (out : alloc.vec.Vec Std.U32)
  (p : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pieces.times_a_loop0_loop0.body w p iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::times_a]: loop body 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.times_a_loop0.body
  (w : Array (Array Std.U32 256#usize) 8#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let out1 ←
      pieces.times_a_loop0_loop0 { start := 0#usize, «end» := 256#usize } w out
        p
    ok (cont (iter1, out1))

/-- [nunatak_stateless::pieces::times_a]: loop 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.times_a_loop0
  (iter : core.ops.range.Range Std.Usize)
  (w : Array (Array Std.U32 256#usize) 8#usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pieces.times_a_loop0.body w iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::times_a]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.times_a
  (a : mldsa.ring.Matrix) (v : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let input ← pieces.nonce_polys v
  let a1 := Array.repeat 256#usize 0#u32
  let w := Array.repeat 8#usize a1
  let s ← lift (Array.to_slice input)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut w)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) input
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let w1 := to_slice_mut_back s2
  let out1 ←
    pieces.times_a_loop0 { start := 0#usize, «end» := params.K } w1 out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w1
  ok out1

/-- [nunatak_stateless::pieces::{nunatak_stateless::pieces::Masks}::expand]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.Masks.expand
  (key : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (nu : Std.U32) (a : Std.U32) :
  Result pieces.Masks
  := do
  let (mask, mask2, dither2) ← oracle.attempt_piece key kd mu nu a
  ok { mask, mask2, dither2 }

/-- [nunatak_stateless::pieces::{impl core::ops::drop::Drop for nunatak_stateless::pieces::Masks}::drop]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.Masks.Insts.CoreOpsDropDrop.drop
  (self : pieces.Masks) : Result pieces.Masks := do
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

/-- [nunatak_stateless::pieces::widen]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.widen
  (w : Std.U32) (dither : Std.U32) (shift : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let modulus ← 16#u64 * i
  let i1 ← lift (UScalar.cast .U64 w)
  let i2 ← 16#u64 * i1
  let i3 ← lift (UScalar.cast .U64 dither)
  let i4 ← i2 + i3
  let x ← i4 + shift
  let i5 ← modulus - 1#u64
  let i6 ← lift (core.num.U64.wrapping_sub i5 x)
  let i7 ← i6 >>> 63#i32
  let «over» ← lift (i7 &&& 1#u64)
  let i8 ← «over» * modulus
  x - i8

/-- [nunatak_stateless::pieces::shift]: loop body 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.shift_loop0.body
  (g : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← 2#u32 * params.G
    let i2 ← Slice.index_usize g i
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← mldsa.ring.mul i1 i3
    let i5 ← mldsa.ring.add i4 params.G
    let i6 ← mldsa.ring.sub 0#u32 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i
    let v1 := index_mut_back i6
    ok (cont (iter1, v1))

/-- [nunatak_stateless::pieces::shift]: loop 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.shift_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.U8)
  (v : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => pieces.shift_loop0.body g iter1 v1)
    (iter, v)

/-- [nunatak_stateless::pieces::shift]: loop body 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.shift_loop1.body
  (w : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w i
    let i2 ← lift (UScalar.cast .U64 params.G)
    let i3 ← 8#u64 * i2
    let i4 ← pieces.widen i1 0#u32 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [nunatak_stateless::pieces::shift]: loop 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.shift_loop1
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => pieces.shift_loop1.body w iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::shift]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.shift
  (a : mldsa.ring.Matrix) (g : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let v1 ←
    pieces.shift_loop0 { start := 0#usize, «end» := params.NONCE_LEN } g v
  let s := alloc.vec.Vec.deref v1
  let w ← pieces.times_a a s
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 params.COMMIT_LEN
  pieces.shift_loop1 { start := 0#usize, «end» := params.COMMIT_LEN } w out

/-- [nunatak_stateless::pieces::commit_xi]: loop body 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.commit_xi_loop.body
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

/-- [nunatak_stateless::pieces::commit_xi]: loop 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.commit_xi_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pieces.commit_xi_loop.body x iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::commit_xi]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.commit_xi (x : Slice Std.U64) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len x
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len x
  pieces.commit_xi_loop { start := 0#usize, «end» := i1 } x out

/-- [nunatak_stateless::pieces::{nunatak_stateless::pieces::Nonce}::x]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.Nonce.x (self : pieces.Nonce) (i : Std.Usize) : Result Std.U64 := do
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

/-- [nunatak_stateless::pieces::{nunatak_stateless::pieces::Nonce}::xi]: loop body 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.Nonce.xi_loop.body
  (self : pieces.Nonce) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← pieces.Nonce.x self i
    let i2 ← mldsa.ring.reduce i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak_stateless::pieces::{nunatak_stateless::pieces::Nonce}::xi]: loop 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.Nonce.xi_loop
  (iter : core.ops.range.Range Std.Usize) (self : pieces.Nonce)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => pieces.Nonce.xi_loop.body self iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::{nunatak_stateless::pieces::Nonce}::xi]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.Nonce.xi
  (self : pieces.Nonce) : Result (alloc.vec.Vec Std.U32) := do
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  pieces.Nonce.xi_loop { start := 0#usize, «end» := params.NONCE_LEN } self out

/-- [nunatak_stateless::pieces::{nunatak_stateless::pieces::Nonce}::expand]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.Nonce.expand
  (key : Array Std.U8 32#usize) (kd : Array Std.U8 64#usize)
  (mu : Array Std.U8 64#usize) (nu : Std.U32) :
  Result pieces.Nonce
  := do
  let (y, dither) ← oracle.nonce_piece key kd mu nu
  ok { y, dither }

/-- [nunatak_stateless::pieces::{impl core::ops::drop::Drop for nunatak_stateless::pieces::Nonce}::drop]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.Nonce.Insts.CoreOpsDropDrop.drop
  (self : pieces.Nonce) : Result pieces.Nonce := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.y
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.dither
  ok { y := v, dither := v1 }

/-- [nunatak_stateless::pieces::quotient]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.quotient (x : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← i * 2201172575745#u128
  let i2 ← i1 >>> 64#i32
  let estimate ← lift (UScalar.cast .U64 i2)
  let i3 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i4 ← estimate * i3
  let rest ← x - i4
  let i5 ← lift (UScalar.cast .U64 mldsa.ring.Q)
  let i6 ← i5 - 1#u64
  let i7 ← lift (core.num.U64.wrapping_sub i6 rest)
  let i8 ← i7 >>> 63#i32
  estimate + i8

/-- [nunatak_stateless::pieces::index]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.index (x : Std.U64) (b : Std.Usize) : Result Std.U32 := do
  let i ← x <<< b
  let i1 ← pieces.quotient i
  ok (UScalar.cast .U32 i1)

/-- [nunatak_stateless::pieces::commit_piece]: loop body 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.commit_piece_loop0.body
  (nonce : pieces.Nonce) (masks : pieces.Masks)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (pieces.Masks × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (masks, v))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        nonce.y i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        masks.mask i
    let i3 ← mldsa.ring.from_signed i2
    let i4 ← mldsa.ring.sub i1 i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i
    let v1 := index_mut_back i4
    ok (cont (iter1, v1))

/-- [nunatak_stateless::pieces::commit_piece]: loop 0:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.commit_piece_loop0
  (iter : core.ops.range.Range Std.Usize) (nonce : pieces.Nonce)
  (masks : pieces.Masks) (v : alloc.vec.Vec Std.U32) :
  Result (pieces.Masks × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, v1) => pieces.commit_piece_loop0.body nonce masks iter1 v1)
    (iter, v)

/-- [nunatak_stateless::pieces::commit_piece]: loop body 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop_body]
def _root_.nunatak_stateless.pieces.commit_piece_loop1.body
  (masks : pieces.Masks) (w : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) w i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        masks.mask2 i
    let i3 ← mldsa.ring.from_signed i2
    let i4 ← mldsa.ring.add i1 i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        masks.dither2 i
    let i6 ← lift (UScalar.cast .U32 i5)
    let i7 ← pieces.widen i4 i6 0#u64
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [nunatak_stateless::pieces::commit_piece]: loop 1:
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[rust_loop]
def _root_.nunatak_stateless.pieces.commit_piece_loop1
  (iter : core.ops.range.Range Std.Usize) (masks : pieces.Masks)
  (w : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => pieces.commit_piece_loop1.body masks w iter1 out1)
    (iter, out)

/-- [nunatak_stateless::pieces::commit_piece]:
    Source: 'nunatak-stateless/src/pieces.rs' -/
def _root_.nunatak_stateless.pieces.commit_piece
  (a : mldsa.ring.Matrix) (nonce : pieces.Nonce) (masks : pieces.Masks) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let (masks1, v1) ←
    pieces.commit_piece_loop0 { start := 0#usize, «end» := params.NONCE_LEN }
      nonce masks v
  let s := alloc.vec.Vec.deref v1
  let w ← pieces.times_a a s
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) v1
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 params.COMMIT_LEN
  let out1 ←
    pieces.commit_piece_loop1 { start := 0#usize, «end» := params.COMMIT_LEN }
      masks1 w out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) w
  ok out1

/-- Trait implementation: [nunatak_stateless::pieces::{impl core::ops::drop::Drop for nunatak_stateless::pieces::Nonce}]
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[reducible]
def _root_.nunatak_stateless.pieces.Nonce.Insts.CoreOpsDropDrop : core.ops.drop.Drop pieces.Nonce := {
  drop := pieces.Nonce.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak_stateless::pieces::{impl core::ops::drop::Drop for nunatak_stateless::pieces::Masks}]
    Source: 'nunatak-stateless/src/pieces.rs' -/
@[reducible]
def _root_.nunatak_stateless.pieces.Masks.Insts.CoreOpsDropDrop : core.ops.drop.Drop pieces.Masks := {
  drop := pieces.Masks.Insts.CoreOpsDropDrop.drop
}

end nunatak_stateless
