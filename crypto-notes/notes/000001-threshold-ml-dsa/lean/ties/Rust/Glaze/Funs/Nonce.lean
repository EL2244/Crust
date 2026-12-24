-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.CoreSrcTuple
import Rust.Glaze.Funs.Draw
import Rust.Glaze.Funs.Fips
import Rust.Glaze.Funs.Fixed
import Rust.Glaze.Funs.Key
import Rust.Glaze.Funs.Latent
import Rust.Glaze.Funs.Normal
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Ring
import Rust.Glaze.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::nonce::{glaze::nonce::Samplers}::with_variances]:
    Source: 'glaze/core/src/nonce.rs' -/
def _root_.glaze.nonce.Samplers.with_variances
  (var : Array (Std.I64 × Std.I64) 2#usize) (l : Std.Usize) (k : Std.Usize) :
  Result nonce.Samplers
  := do
  let (i, _) ← Array.index_usize var 0#usize
  let i1 ← lift (IScalar.hcast .U64 i)
  let (_, i2) ← Array.index_usize var 0#usize
  let i3 ← lift (IScalar.hcast .U64 i2)
  let (i4, _) ← Array.index_usize var 1#usize
  let i5 ← lift (IScalar.hcast .U64 i4)
  let (_, i6) ← Array.index_usize var 1#usize
  let i7 ← lift (IScalar.hcast .U64 i6)
  let shape ← gauss.Shape.new (i1, i3) (i5, i7) l k
  let r ← normal.Rounder.new
  ok { shape, wide := none, rounder := r, l, k, cell := 0#i64 }

/-- [glaze::nonce::{glaze::nonce::Samplers}::new]:
    Source: 'glaze/core/src/nonce.rs' -/
def _root_.glaze.nonce.Samplers.new (d : params.Derived) : Result nonce.Samplers := do
  let a ← key.draw_variances d
  let i ← params.Format.l d.format
  let i1 ← params.Format.k d.format
  let s ← nonce.Samplers.with_variances a i i1
  let b ←
    Pair.Insts.CoreCmpPartialEqPair.ne core.cmp.PartialEqI64
      core.cmp.PartialEqI64 d.var0 d.var2
  if b
  then
    let a1 ← key.three_variances d
    let (i2, i3) ← Array.index_usize a1 1#usize
    let i4 ← lift (IScalar.hcast .U64 i2)
    let i5 ← lift (IScalar.hcast .U64 i3)
    let p ← gauss.Planes.new (i4, i5) 1#usize
    ok { s with wide := (some p), cell := d.cell }
  else ok { s with cell := d.cell }

/-- [glaze::nonce::draw_wide]: loop body 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.draw_wide_loop0_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (words : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec Std.U64)) (draw.Draw × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, words))
  | some i =>
    let (i1, d1) ← draw.Draw.u64 d
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        words i
    let words1 := index_mut_back i1
    ok (cont (iter1, d1, words1))

/-- [glaze::nonce::draw_wide]: loop 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.draw_wide_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (words : alloc.vec.Vec Std.U64) :
  Result (draw.Draw × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, d1, words1) => nonce.draw_wide_loop0_loop0.body iter1 d1
      words1)
    (iter, d, words)

/-- [glaze::nonce::draw_wide]: loop body 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.draw_wide_loop0.body
  (planes : gauss.Planes) (d : draw.Draw) (words : alloc.vec.Vec Std.U64)
  (one : Array (Array Std.I32 256#usize) 1#usize) (good : Bool) :
  Result (ControlFlow (draw.Draw × (alloc.vec.Vec Std.U64) × (Array (Array
    Std.I32 256#usize) 1#usize) × Bool) (draw.Draw × (alloc.vec.Vec Std.U64) ×
    (Array (Array Std.I32 256#usize) 1#usize)))
  := do
  if good
  then ok (done (d, words, one))
  else
    let i := alloc.vec.Vec.len words
    let (d1, words1) ←
      nonce.draw_wide_loop0_loop0 { start := 0#usize, «end» := i } d words
    let s := alloc.vec.Vec.deref words1
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut one)
    let (b, s2) ← gauss.Planes.sample planes s s1
    let good1 ← ct.open core.core.marker.CopyBool b
    let one1 := to_slice_mut_back s2
    ok (cont (d1, words1, one1, good1))

/-- [glaze::nonce::draw_wide]: loop 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.draw_wide_loop0
  (planes : gauss.Planes) (d : draw.Draw) (words : alloc.vec.Vec Std.U64)
  (one : Array (Array Std.I32 256#usize) 1#usize) (good : Bool) :
  Result (draw.Draw × (alloc.vec.Vec Std.U64) × (Array (Array Std.I32
    256#usize) 1#usize))
  := do
  loop
    (fun (d1, words1, one1, good1) => nonce.draw_wide_loop0.body planes d1
      words1 one1 good1)
    (d, words, one, good)

/-- [glaze::nonce::draw_wide]: loop body 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.draw_wide_loop1.body
  (one : Array (Array Std.I32 256#usize) 1#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Array.index_usize one 0#usize
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let a1 ← Array.update out i i2
    ok (cont (iter1, a1))

/-- [glaze::nonce::draw_wide]: loop 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.draw_wide_loop1
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.I64 256#usize)
  (one : Array (Array Std.I32 256#usize) 1#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => nonce.draw_wide_loop1.body one iter1 out1)
    (iter, out)

/-- [glaze::nonce::draw_wide]:
    Source: 'glaze/core/src/nonce.rs' -/
def _root_.glaze.nonce.draw_wide
  (planes : gauss.Planes) (d : draw.Draw) (out : Array Std.I64 256#usize) :
  Result (draw.Draw × (Array Std.I64 256#usize))
  := do
  let i ← gauss.Planes.words planes
  let words ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let a := Array.repeat 256#usize 0#i32
  let one := Array.repeat 1#usize a
  let (d1, words1, one1) ← nonce.draw_wide_loop0 planes d words one false
  let out1 ←
    nonce.draw_wide_loop1 { start := 0#usize, «end» := ring.N } out one1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) words1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) one1
  ok (d1, out1)

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop body 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.Samplers.draw_two_loop0_loop0.body
  (iter : core.slice.iter.IterMut (Array Std.U8 136#usize))
  (back : core.slice.iter.IterMut (Array Std.U8 136#usize) →
  core.slice.iter.IterMut (Array Std.U8 136#usize)) (d : draw.Draw) :
  Result (ControlFlow ((core.slice.iter.IterMut (Array Std.U8 136#usize)) ×
    (core.slice.iter.IterMut (Array Std.U8 136#usize) → core.slice.iter.IterMut
    (Array Std.U8 136#usize)) × draw.Draw) (draw.Draw ×
    (core.slice.iter.IterMut (Array Std.U8 136#usize)) ×
    (core.slice.iter.IterMut (Array Std.U8 136#usize) → core.slice.iter.IterMut
    (Array Std.U8 136#usize))))
  := do
  let (o, iter1, next_back) ← core.slice.iter.IteratorIterMut.next iter
  match o with
  | none =>
    ok (done (d, iter1, fun im => let im1 := next_back im none
                                  back im1))
  | some b =>
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (d1, s1) ← draw.Draw.fill d s
    let b1 := to_slice_mut_back s1
    ok (cont (iter1, fun im => let im1 := next_back im (some b1)
                               back im1, d1))

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.Samplers.draw_two_loop0_loop0
  (iter : core.slice.iter.IterMut (Array Std.U8 136#usize))
  (back : core.slice.iter.IterMut (Array Std.U8 136#usize) →
  core.slice.iter.IterMut (Array Std.U8 136#usize)) (d : draw.Draw) :
  Result (draw.Draw × (core.slice.iter.IterMut (Array Std.U8 136#usize)) ×
    (core.slice.iter.IterMut (Array Std.U8 136#usize) → core.slice.iter.IterMut
    (Array Std.U8 136#usize)))
  := do
  loop
    (fun (iter1, back1, d1) => nonce.Samplers.draw_two_loop0_loop0.body iter1
      back1 d1)
    (iter, back, d)

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop body 3:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.Samplers.draw_two_loop0_loop1_loop0.body
  (i : Std.Usize) (one : alloc.vec.Vec (Array Std.I32 256#usize))
  (two : alloc.vec.Vec (Array Std.I32 256#usize)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (q : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done q)
  | some i1 =>
    let i2 ←
      if j < i
      then
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I32 256#usize)) one j
        Array.index_usize a i1
      else
        do
        let i3 ← j - i
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.I32 256#usize)) two i3
        Array.index_usize a i1
    let i3 ← lift (IScalar.cast .I64 i2)
    let a ← Array.update q i1 i3
    ok (cont (iter1, a))

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop 3:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.Samplers.draw_two_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (one : alloc.vec.Vec (Array Std.I32 256#usize))
  (two : alloc.vec.Vec (Array Std.I32 256#usize)) (j : Std.Usize)
  (q : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, q1) => nonce.Samplers.draw_two_loop0_loop1_loop0.body i one
      two j iter1 q1)
    (iter, q)

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop body 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.Samplers.draw_two_loop0_loop1.body
  (i : Std.Usize) (one : alloc.vec.Vec (Array Std.I32 256#usize))
  (two : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let q := Array.repeat 256#usize 0#i64
    let q1 ←
      nonce.Samplers.draw_two_loop0_loop1_loop0
        { start := 0#usize, «end» := ring.N } i one two j q
    let out1 ← alloc.vec.Vec.push out q1
    ok (cont (iter1, out1))

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.Samplers.draw_two_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (one : alloc.vec.Vec (Array Std.I32 256#usize))
  (two : alloc.vec.Vec (Array Std.I32 256#usize))
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, out1) => nonce.Samplers.draw_two_loop0_loop1.body i one two
      iter1 out1)
    (iter, out)

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop body 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.Samplers.draw_two_loop0.body
  (self : nonce.Samplers) (d : draw.Draw) :
  Result (ControlFlow draw.Draw ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    draw.Draw))
  := do
  let a := Array.repeat 136#usize 0#u8
  let i ← gauss.Shape.blocks self.shape
  let blocks ←
    alloc.vec.from_elem (core.clone.CloneArray 136#usize core.clone.CloneU8) a
      i
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut blocks)
  let (iter, iter_mut_back) ← core.slice.Slice.iter_mut s
  let (d1, im, back) ←
    nonce.Samplers.draw_two_loop0_loop0 iter (fun im1 => im1) d
  let a1 := Array.repeat 256#usize 0#i32
  let one ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a1 self.l
  let a2 := Array.repeat 256#usize 0#i32
  let two ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI32)
      a2 self.k
  let im1 := back im
  let s1 := iter_mut_back im1
  let blocks1 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref blocks1
  let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut one)
  let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut two)
  let (b, s5, s6) ← gauss.Shape.sample self.shape s2 s3 s4
  let good ← ct.open core.core.marker.CopyBool b
  let i1 ← self.l + self.k
  let out := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) i1
  let i2 ← self.l + self.k
  let two1 := deref_mut_back2 s6
  let one1 := deref_mut_back1 s5
  let out1 ←
    nonce.Samplers.draw_two_loop0_loop1 { start := 0#usize, «end» := i2 }
      self.l one1 two1 out
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      136#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      blocks1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
      one1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes))
      two1
  if good
  then ok (done (out1, d1))
  else
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
        out1
    ok (cont d1)

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]: loop 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.Samplers.draw_two_loop0
  (self : nonce.Samplers) (d : draw.Draw) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × draw.Draw)
  := do
  loop
    (fun d1 => nonce.Samplers.draw_two_loop0.body self d1)
    d

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw_two]:
    Source: 'glaze/core/src/nonce.rs' -/
@[reducible]
def _root_.glaze.nonce.Samplers.draw_two
  (self : nonce.Samplers) (d : draw.Draw) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × draw.Draw)
  := do
  nonce.Samplers.draw_two_loop0 self d

/-- [glaze::nonce::{glaze::nonce::Samplers}::draw]:
    Source: 'glaze/core/src/nonce.rs' -/
def _root_.glaze.nonce.Samplers.draw
  (self : nonce.Samplers) (d : draw.Draw) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × draw.Draw)
  := do
  let (out, d1) ← nonce.Samplers.draw_two self d
  match self.wide with
  | none => ok (out, d1)
  | some planes =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) out self.l
    let (d2, a1) ← nonce.draw_wide planes d1 a
    let out1 := index_mut_back a1
    ok (out1, d2)

/-- [glaze::nonce::{impl core::ops::drop::Drop for glaze::nonce::Nonce}::drop]:
    Source: 'glaze/core/src/nonce.rs' -/
def _root_.glaze.nonce.Nonce.Insts.CoreOpsDropDrop.drop
  (self : nonce.Nonce) : Result nonce.Nonce := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      self.y
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U16.Insts.ZeroizeDefaultIsZeroes))
      self.cells
  ok { y := v, cells := v1 }

/-- Trait implementation: [glaze::nonce::{impl core::ops::drop::Drop for glaze::nonce::Nonce}]
    Source: 'glaze/core/src/nonce.rs' -/
@[reducible]
def _root_.glaze.nonce.Nonce.Insts.CoreOpsDropDrop : core.ops.drop.Drop nonce.Nonce := {
  drop := nonce.Nonce.Insts.CoreOpsDropDrop.drop
}

/-- [glaze::nonce::centres::GUARD]
    Source: 'glaze/core/src/nonce.rs' -/
@[global_simps, irreducible]
def _root_.glaze.nonce.centres.GUARD : Result Std.U32 := latent.BITS - fixed.FRAC

/-- [glaze::nonce::centres]: loop body 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.centres_loop0.body
  (g0 : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (gg : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done gg)
  | some i =>
    let i1 ← Slice.index_usize g0 i
    let i2 ← ring.WIDE - latent.BITS
    let i3 ← i1 <<< i2
    let a ← Array.update gg i i3
    ok (cont (iter1, a))

/-- [glaze::nonce::centres]: loop 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.centres_loop0
  (iter : core.ops.range.Range Std.Usize) (g0 : Slice Std.I128)
  (gg : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, gg1) => nonce.centres_loop0.body g0 iter1 gg1)
    (iter, gg)

/-- [glaze::nonce::centres]: loop body 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.centres_loop1.body
  (h : Array Std.I128 256#usize) (down : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (h80 : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done h80)
  | some i =>
    let i1 ← Array.index_usize h i
    let i2 ← down - 1#u32
    let i3 ← 1#i128 <<< i2
    let i4 ← i1 + i3
    let i5 ← i4 >>> down
    let a ← Array.update h80 i i5
    ok (cont (iter1, a))

/-- [glaze::nonce::centres]: loop 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.centres_loop1
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.I128 256#usize)
  (down : Std.U32) (h80 : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, h801) => nonce.centres_loop1.body h down iter1 h801)
    (iter, h80)

/-- [glaze::nonce::centres]: loop body 3:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.centres_loop2_loop0.body
  (n0 : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (xh : Array Std.I128 256#usize) (iter : core.ops.range.Range Std.Usize)
  (c : Array Std.I128 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I128
    256#usize)) (Array Std.I128 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some i =>
    let a ← Slice.index_usize n0 j
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← i2 <<< fixed.FRAC
    let i4 ← Array.index_usize xh i
    let i5 ← nonce.centres.GUARD
    let i6 ← i5 - 1#u32
    let i7 ← 1#i128 <<< i6
    let i8 ← i4 + i7
    let i9 ← nonce.centres.GUARD
    let i10 ← i8 >>> i9
    let i11 ← i3 + i10
    let a1 ← Array.update c i i11
    ok (cont (iter1, a1))

/-- [glaze::nonce::centres]: loop 3:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.centres_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (n0 : Slice (Array Std.I64 256#usize)) (j : Std.Usize)
  (xh : Array Std.I128 256#usize) (c : Array Std.I128 256#usize) :
  Result (Array Std.I128 256#usize)
  := do
  loop
    (fun (iter1, c1) => nonce.centres_loop2_loop0.body n0 j xh iter1 c1)
    (iter, c)

/-- [glaze::nonce::centres]: loop body 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.centres_loop2.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (n0 : Slice (Array Std.I64 256#usize)) (h80 : Array Std.I128 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I128 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I128 256#usize))) (alloc.vec.Vec (Array Std.I128 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v j
    let xh ← ring.mul_int a h80
    let c := Array.repeat 256#usize 0#i128
    let c1 ←
      nonce.centres_loop2_loop0 { start := 0#usize, «end» := ring.N } n0 j xh c
    let out1 ← alloc.vec.Vec.push out c1
    ok (cont (iter1, out1))

/-- [glaze::nonce::centres]: loop 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.centres_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (n0 : Slice (Array Std.I64 256#usize)) (h80 : Array Std.I128 256#usize)
  (out : alloc.vec.Vec (Array Std.I128 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I128 256#usize))
  := do
  loop
    (fun (iter1, out1) => nonce.centres_loop2.body v n0 h80 iter1 out1)
    (iter, out)

/-- [glaze::nonce::centres]:
    Source: 'glaze/core/src/nonce.rs' -/
def _root_.glaze.nonce.centres
  (t : key.Tested) (g0 : Slice Std.I128) (n0 : Slice (Array Std.I64 256#usize))
  :
  Result (alloc.vec.Vec (Array Std.I128 256#usize))
  := do
  let gg := Array.repeat 256#usize 0#i128
  let gg1 ← nonce.centres_loop0 { start := 0#usize, «end» := ring.N } g0 gg
  let head ← ring.mul_wide t.inverse gg1
  let sc ← lift (IScalar.cast .I128 t.rest.scale)
  let s := alloc.vec.Vec.deref t.rest.x
  let w ← key.weigh_rest t.l s n0 t.variances t.wide sc
  let a ← ring.mul_wide t.phi w
  let h ← ring.sub head a
  let down ← ring.WIDE - latent.BITS
  let h80 := Array.repeat 256#usize 0#i128
  let h801 ←
    nonce.centres_loop1 { start := 0#usize, «end» := ring.N } h down h80
  let i := Slice.len n0
  let out := alloc.vec.Vec.with_capacity (Array Std.I128 256#usize) i
  let i1 := Slice.len n0
  nonce.centres_loop2 { start := 0#usize, «end» := i1 } t.rest.x n0 h801 out

/-- [glaze::nonce::build]: loop body 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.build_loop0_loop0_loop0.body
  (r : normal.Rounder) (cs : alloc.vec.Vec (Array Std.I128 256#usize))
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (yj : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw × (Array
    Std.I64 256#usize)) (draw.Draw × (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, yj))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I128 256#usize)) cs j
    let i1 ← Array.index_usize a i
    let (i2, d1) ← normal.Rounder.round r d i1
    let a1 ← Array.update yj i i2
    ok (cont (iter1, d1, a1))

/-- [glaze::nonce::build]: loop 2:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.build_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw) (r : normal.Rounder)
  (cs : alloc.vec.Vec (Array Std.I128 256#usize)) (j : Std.Usize)
  (yj : Array Std.I64 256#usize) :
  Result (draw.Draw × (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, d1, yj1) => nonce.build_loop0_loop0_loop0.body r cs j iter1 d1
      yj1)
    (iter, d, yj)

/-- [glaze::nonce::build]: loop body 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.build_loop0_loop0.body
  (r : normal.Rounder) (cs : alloc.vec.Vec (Array Std.I128 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw)
  (y : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × draw.Draw ×
    (alloc.vec.Vec (Array Std.I64 256#usize))) (draw.Draw × (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, y))
  | some j =>
    let yj := Array.repeat 256#usize 0#i64
    let (d1, yj1) ←
      nonce.build_loop0_loop0_loop0 { start := 0#usize, «end» := ring.N } d r
        cs j yj
    let y1 ← alloc.vec.Vec.push y yj1
    ok (cont (iter1, d1, y1))

/-- [glaze::nonce::build]: loop 1:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.build_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : draw.Draw) (r : normal.Rounder)
  (cs : alloc.vec.Vec (Array Std.I128 256#usize))
  (y : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (draw.Draw × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, d1, y1) => nonce.build_loop0_loop0.body r cs iter1 d1 y1)
    (iter, d, y)

/-- [glaze::nonce::build]: loop body 4:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.build_loop0_loop1_loop0.body
  (i : Std.I64) (w : alloc.vec.Vec (Array Std.U32 256#usize)) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (top : Bool)
  (c : Array Std.U16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (Array Std.U16
    256#usize)) (Bool × (Array Std.U16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, c))
  | some i1 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) w r
    let i2 ← Array.index_usize a i1
    let i3 ← lift (UScalar.hcast .I64 i2)
    let i4 ← params.Q - 1#i64
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) w r
    let i5 ← Array.index_usize a1 i1
    let i6 ← lift (UScalar.cast .U64 i5)
    let i7 ← lift (IScalar.hcast .U64 i)
    let i8 ← glaze_proof.field.quotient i6 i7
    let i9 ← lift (UScalar.cast .U16 i8)
    let a2 ← Array.update c i1 i9
    ok (cont (iter1, top || (i3 = i4), a2))

/-- [glaze::nonce::build]: loop 4:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.build_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) (top : Bool) (r : Std.Usize)
  (c : Array Std.U16 256#usize) :
  Result (Bool × (Array Std.U16 256#usize))
  := do
  loop
    (fun (iter1, top1, c1) => nonce.build_loop0_loop1_loop0.body i w r iter1
      top1 c1)
    (iter, top, c)

/-- [glaze::nonce::build]: loop body 3:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.build_loop0_loop1.body
  (i : Std.I64) (w : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (top : Bool)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    (Array Std.U16 256#usize))) (Bool × (alloc.vec.Vec (Array Std.U16
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (top, cells))
  | some r =>
    let c := Array.repeat 256#usize 0#u16
    let (top1, c1) ←
      nonce.build_loop0_loop1_loop0 { start := 0#usize, «end» := 256#usize } i
        w top r c
    let cells1 ← alloc.vec.Vec.push cells c1
    ok (cont (iter1, top1, cells1))

/-- [glaze::nonce::build]: loop 3:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.build_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (w : alloc.vec.Vec (Array Std.U32 256#usize)) (top : Bool)
  (cells : alloc.vec.Vec (Array Std.U16 256#usize)) :
  Result (Bool × (alloc.vec.Vec (Array Std.U16 256#usize)))
  := do
  loop
    (fun (iter1, top1, cells1) => nonce.build_loop0_loop1.body i w iter1 top1
      cells1)
    (iter, top, cells)

/-- [glaze::nonce::build]: loop body 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop_body]
def _root_.glaze.nonce.build_loop0.body
  (s : nonce.Samplers) (p : fips.Public) (t : key.Tested) (g0 : Slice Std.I128)
  (d : draw.Draw) :
  Result (ControlFlow draw.Draw ((alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (alloc.vec.Vec (Array Std.U16 256#usize)) × draw.Draw))
  := do
  let (n0, d1) ← nonce.Samplers.draw s d
  let s1 := alloc.vec.Vec.deref n0
  let cs ← nonce.centres t g0 s1
  let i ← s.l + s.k
  let y := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) i
  let i1 ← s.l + s.k
  let (d2, y1) ←
    nonce.build_loop0_loop0 { start := 0#usize, «end» := i1 } d1 s.rounder cs y
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) n0
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket I128.Insts.ZeroizeDefaultIsZeroes)) cs
  let s2 := alloc.vec.Vec.deref y1
  let w ← fips.Public.image p s2
  let cells := alloc.vec.Vec.with_capacity (Array Std.U16 256#usize) s.k
  let (top, cells1) ←
    nonce.build_loop0_loop1 { start := 0#usize, «end» := s.k } s.cell w false
      cells
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) w
  let b ← ct.open core.core.marker.CopyBool top
  if b
  then ok (cont d2)
  else ok (done (y1, cells1, d2))

/-- [glaze::nonce::build]: loop 0:
    Source: 'glaze/core/src/nonce.rs' -/
@[rust_loop]
def _root_.glaze.nonce.build_loop0
  (d : draw.Draw) (s : nonce.Samplers) (p : fips.Public) (t : key.Tested)
  (g0 : Slice Std.I128) :
  Result ((alloc.vec.Vec (Array Std.I64 256#usize)) × (alloc.vec.Vec (Array
    Std.U16 256#usize)) × draw.Draw)
  := do
  loop
    (fun d1 => nonce.build_loop0.body s p t g0 d1)
    d

/-- [glaze::nonce::build]:
    Source: 'glaze/core/src/nonce.rs' -/
def _root_.glaze.nonce.build
  (d : draw.Draw) (s : nonce.Samplers) (p : fips.Public) (t : key.Tested)
  (g0 : Slice Std.I128) :
  Result (nonce.Nonce × draw.Draw)
  := do
  let (v, v1, d1) ← nonce.build_loop0 d s p t g0
  ok ({ y := v, cells := v1 }, d1)

end glaze
