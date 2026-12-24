-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.Pingo.Models
import Rust.PingoHelpedDealt.Funs.DealtFp
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::relation::rows::ROWS]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rows.ROWS : Std.Usize := 96#usize

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Scale}::len]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Scale.len
  (self : dealt.relation.rows.Scale) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize self.bits)
  let i1 ← dealt.relation.rows.ROWS * i
  i1 / 8#usize

/-- [glaze_helped::dealt::relation::rows::weights]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.weights_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (alloc.vec.Vec dealt.fp.Ext)) (alloc.vec.Vec dealt.fp.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (e, s1) ← dealt.fp.Ext.draw s
    let out1 ← alloc.vec.Vec.push out e
    ok (cont (iter1, s1, out1))

/-- [glaze_helped::dealt::relation::rows::weights]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.weights_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (out : alloc.vec.Vec dealt.fp.Ext) :
  Result (alloc.vec.Vec dealt.fp.Ext)
  := do
  loop
    (fun (iter1, s1, out1) => dealt.relation.rows.weights_loop.body iter1 s1
      out1)
    (iter, s, out)

/-- [glaze_helped::dealt::relation::rows::weights]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.weights
  (label : Str) (h : Array Std.U8 64#usize) (sums : Slice Std.U8)
  (count : Std.Usize) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec dealt.fp.Ext))
  := do
  let s ← lift (Array.to_slice h)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ s, sums ]))
  let s2 ← pingo.hash.xof label s1
  let next := Array.repeat 64#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut next)
  let (s4, s5) ← mldsa.keccak.Stream.squeeze s2 s3
  let out := alloc.vec.Vec.with_capacity dealt.fp.Ext count
  let next1 := to_slice_mut_back s5
  let out1 ←
    dealt.relation.rows.weights_loop { start := 0#usize, «end» := count } s4
      out
  ok (next1, out1)

/-- [glaze_helped::dealt::relation::rows::BLOCK]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rows.BLOCK : Std.Usize := 136#usize

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Entries}::row]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.Entries.row_loop.body
  (self : dealt.relation.rows.Entries) (out : Slice Std.I32) (i : Std.Usize) :
  Result (ControlFlow (dealt.relation.rows.Entries × (Slice Std.I32) ×
    Std.Usize) (dealt.relation.rows.Entries × (Slice Std.I32)))
  := do
  let i1 := Slice.len out
  if i < i1
  then
    let (s, a, i2) ←
      if self.at = dealt.relation.rows.BLOCK
      then
        do
        let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut self.block)
        let (s2, s3) ← mldsa.keccak.Stream.squeeze self.s s1
        let a1 := to_slice_mut_back s3
        ok (s2, a1, 0#usize)
      else ok (self.s, self.block, self.at)
    let i3 ← Array.index_usize a i2
    let b ← lift (UScalar.hcast .I32 i3)
    let i4 ← i2 + 1#usize
    let i5 ← lift (core.num.I32.wrapping_mul b 205#i32)
    let i6 ← i5 >>> 10#i32
    let i7 ← lift (core.num.I32.wrapping_mul i6 5#i32)
    let i8 ← lift (core.num.I32.wrapping_sub b i7)
    let i9 ← lift (core.num.I32.wrapping_sub i8 2#i32)
    let s1 ← Slice.update out i i9
    let i10 ← lift (core.num.I32.wrapping_sub b 255#i32)
    let i11 ← i10 >>> 31#i32
    let i12 ← lift (i11 &&& 1#i32)
    let i13 ← ct.open core.marker.CopyI32 i12
    let i14 ← lift (IScalar.hcast .Usize i13)
    let i15 ← i + i14
    ok (cont ({ s, block := a, «at» := i4 }, s1, i15))
  else ok (done (self, out))

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Entries}::row]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.Entries.row_loop
  (self : dealt.relation.rows.Entries) (out : Slice Std.I32) (i : Std.Usize) :
  Result (dealt.relation.rows.Entries × (Slice Std.I32))
  := do
  loop
    (fun (self1, out1, i1) => dealt.relation.rows.Entries.row_loop.body self1
      out1 i1)
    (self, out, i)

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Entries}::row]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.rows.Entries.row
  (self : dealt.relation.rows.Entries) (out : Slice Std.I32) :
  Result (dealt.relation.rows.Entries × (Slice Std.I32))
  := do
  dealt.relation.rows.Entries.row_loop self out 0#usize

/-- [glaze_helped::dealt::relation::rows::sums]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.sums_loop0_loop0.body
  (x : Slice Std.I64) (row : zeroize.Zeroizing (alloc.vec.Vec Std.I32))
  (iter : core.ops.range.Range Std.Usize) (z : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64) Std.I64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I32.Insts.ZeroizeDefaultIsZeroes)) row
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Slice.index_usize x i
    let i4 ← lift (core.num.I64.wrapping_mul i2 i3)
    let z1 ← lift (core.num.I64.wrapping_add z i4)
    ok (cont (iter1, z1))

/-- [glaze_helped::dealt::relation::rows::sums]: loop 1:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I64)
  (row : zeroize.Zeroizing (alloc.vec.Vec Std.I32)) (z : Std.I64) :
  Result Std.I64
  := do
  loop
    (fun (iter1, z1) => dealt.relation.rows.sums_loop0_loop0.body x row iter1
      z1)
    (iter, z)

/-- [glaze_helped::dealt::relation::rows::sums]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.sums_loop0.body
  (scale : dealt.relation.rows.Scale) (x : Slice Std.I64) (y : Slice Std.I64)
  (e : dealt.relation.rows.Entries) (out : Slice Std.U32)
  (row : zeroize.Zeroizing (alloc.vec.Vec Std.I32)) (t : Std.Usize)
  (pass : Bool) :
  Result (ControlFlow (dealt.relation.rows.Entries × (Slice Std.U32) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I32)) × Std.Usize × Bool) (Bool ×
    dealt.relation.rows.Entries × (Slice Std.U32)))
  := do
  if pass
  then
    if t < dealt.relation.rows.ROWS
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I32.Insts.ZeroizeDefaultIsZeroes)) row
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let (e1, s1) ← dealt.relation.rows.Entries.row e s
      let i ← Slice.index_usize y t
      let i1 ← 23#i64 * scale.b0
      let z ← lift (core.num.I64.wrapping_add i i1)
      let i2 := Slice.len x
      let v1 := deref_mut_back1 s1
      let row1 := deref_mut_back v1
      let z1 ←
        dealt.relation.rows.sums_loop0_loop0 { start := 0#usize, «end» := i2 }
          x row1 z
      let i3 ← 46#i64 * scale.b0
      let i4 ← lift (core.num.I64.wrapping_sub i3 z1)
      let i5 ← lift (z1 ||| i4)
      let i6 ← core.hint.black_box i5
      let pass1 ← ct.open core.core.marker.CopyBool (i6 >= 0#i64)
      let i7 ← lift (IScalar.hcast .U32 z1)
      let s2 ← Slice.update out t i7
      let t1 ← t + 1#usize
      ok (cont (e1, s2, row1, t1, pass1))
    else ok (done (true, e, out))
  else ok (done (false, e, out))

/-- [glaze_helped::dealt::relation::rows::sums]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.sums_loop0
  (scale : dealt.relation.rows.Scale) (e : dealt.relation.rows.Entries)
  (x : Slice Std.I64) (y : Slice Std.I64) (out : Slice Std.U32)
  (row : zeroize.Zeroizing (alloc.vec.Vec Std.I32)) (t : Std.Usize)
  (pass : Bool) :
  Result (Bool × dealt.relation.rows.Entries × (Slice Std.U32))
  := do
  loop
    (fun (e1, out1, row1, t1, pass1) => dealt.relation.rows.sums_loop0.body
      scale x y e1 out1 row1 t1 pass1)
    (e, out, row, t, pass)

/-- [glaze_helped::dealt::relation::rows::sums]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.sums
  (scale : dealt.relation.rows.Scale) (e : dealt.relation.rows.Entries)
  (x : Slice Std.I64) (y : Slice Std.I64) (out : Slice Std.U32) :
  Result (Bool × dealt.relation.rows.Entries × (Slice Std.U32))
  := do
  let i := Slice.len x
  let v ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i
  let row ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) v
  dealt.relation.rows.sums_loop0 scale e x y out row 0#usize true

/-- [glaze_helped::dealt::relation::rows::{impl core::ops::drop::Drop for glaze_helped::dealt::relation::rows::Entries}::drop]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Entries.Insts.CoreOpsDropDrop.drop
  (self : dealt.relation.rows.Entries) :
  Result dealt.relation.rows.Entries
  := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.block
  ok { self with block := a }

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Entries}::new]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Entries.new
  (fixed : mldsa.keccak.Xof) (masked : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × dealt.relation.rows.Entries)
  := do
  let x ← mldsa.keccak.Xof.Insts.CoreCloneClone.clone fixed
  let h := Array.repeat 64#usize 0#u8
  let x1 ← mldsa.keccak.Xof.absorb_string x masked
  let s ← mldsa.keccak.Xof.finish x1
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut h)
  let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
  let h1 := to_slice_mut_back s3
  let a := Array.repeat 136#usize 0#u8
  ok (h1, { s := s2, block := a, «at» := dealt.relation.rows.BLOCK })

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Scale}::mask]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.Scale.mask_loop.body
  (self : dealt.relation.rows.Scale) (d : glaze.draw.Draw) :
  Result (ControlFlow glaze.draw.Draw (Std.I64 × glaze.draw.Draw × Std.I64))
  := do
  let a := Array.repeat 4#usize 0#u8
  let b ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 4#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) b
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let a2 := index_mut_back s1
  let b1 := deref_mut_back a2
  let a3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) b1
  let i ← lift (core.num.U32.from_le_bytes a3)
  let i1 ← 1#u32 <<< self.bits
  let i2 ← i1 - 1#u32
  let i3 ← lift (i &&& i2)
  let y ← lift (UScalar.hcast .I64 i3)
  let i4 ← 48#i64 * self.b0
  let i5 ← lift (core.num.I64.wrapping_sub i4 y)
  let i6 ← core.hint.black_box i5
  let b2 ← ct.open core.core.marker.CopyBool (i6 >= 0#i64)
  if b2
  then ok (done (self.b0, d1, y))
  else ok (cont d1)

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Scale}::mask]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.Scale.mask_loop
  (self : dealt.relation.rows.Scale) (d : glaze.draw.Draw) :
  Result (Std.I64 × glaze.draw.Draw × Std.I64)
  := do
  loop
    (fun d1 => dealt.relation.rows.Scale.mask_loop.body self d1)
    d

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Scale}::mask]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Scale.mask
  (self : dealt.relation.rows.Scale) (d : glaze.draw.Draw) :
  Result (Std.I64 × glaze.draw.Draw)
  := do
  let (i, d1, y) ← dealt.relation.rows.Scale.mask_loop self d
  let i1 ← 24#i64 * i
  let i2 ← lift (core.num.I64.wrapping_sub y i1)
  ok (i2, d1)

/-- [glaze_helped::dealt::relation::rows::TRIES]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[global_simps, irreducible]
def _root_.glaze_helped.dealt.relation.rows.TRIES : Result Std.Usize := 1#usize <<< 13#i32

/-- [glaze_helped::dealt::relation::rows::draw]: loop body 1:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.draw_loop0_loop0.body
  (scale : dealt.relation.rows.Scale) (zero : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (glaze.draw.Draw × (zeroize.Zeroizing
    (alloc.vec.Vec Std.I64)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, y, masked))
  | some t =>
    let (i, d1) ← dealt.relation.rows.Scale.mask scale d
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) y
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        t
    let v1 := index_mut_back i
    let y1 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) y1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v2 t
    let i2 ← lift (IScalar.cast .I128 i1)
    let f ← dealt.fp.Fp.signed i2
    let f1 ← Slice.index_usize zero t
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) masked
    let v4 ← dealt.fp.Fp.encode f2 v3
    let masked1 := deref_mut_back1 v4
    ok (cont (iter1, d1, y1, masked1))

/-- [glaze_helped::dealt::relation::rows::draw]: loop 1:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.draw_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (scale : dealt.relation.rows.Scale)
  (zero : Slice dealt.fp.Fp) (d : glaze.draw.Draw)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, d1, y1, masked1) => dealt.relation.rows.draw_loop0_loop0.body
      scale zero iter1 d1 y1 masked1)
    (iter, d, y, masked)

/-- [glaze_helped::dealt::relation::rows::draw]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.draw_loop0.body
  (scale : dealt.relation.rows.Scale) (fixed : mldsa.keccak.Xof)
  (x : Slice Std.I64) (zero : Slice dealt.fp.Fp) (d : glaze.draw.Draw)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (tries : Std.Usize)
  (h : zeroize.Zeroizing (Array Std.U8 64#usize)) (pass : Bool) :
  Result (ControlFlow (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec
    Std.I64)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × Std.Usize × (zeroize.Zeroizing (Array Std.U8
    64#usize)) × Bool) (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (Array Std.U8 64#usize)) × Bool))
  := do
  if pass
  then ok (done (d, masked, z, h, true))
  else
    let i ← dealt.relation.rows.TRIES
    if tries < i
    then
      let (v, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) masked
      let v1 ← alloc.vec.Vec.clear Global v
      let masked1 := deref_mut_back v1
      let (d1, y1, masked2) ←
        dealt.relation.rows.draw_loop0_loop0
          { start := 0#usize, «end» := dealt.relation.rows.ROWS } scale zero d
          y masked1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) masked2
      let s := alloc.vec.Vec.deref v2
      let (first, e) ← dealt.relation.rows.Entries.new fixed s
      let (_, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) h
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          I64.Insts.ZeroizeDefaultIsZeroes)) y1
      let s1 := alloc.vec.Vec.deref v3
      let (v4, deref_mut_back2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z
      let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
      let (pass1, _, s3) ← dealt.relation.rows.sums scale e x s1 s2
      let tries1 ← tries + 1#usize
      let v5 := deref_mut_back3 s3
      let z1 := deref_mut_back2 v5
      let h1 := deref_mut_back1 first
      ok (cont (d1, y1, masked2, z1, tries1, h1, pass1))
    else ok (done (d, masked, z, h, false))

/-- [glaze_helped::dealt::relation::rows::draw]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.draw_loop0
  (scale : dealt.relation.rows.Scale) (fixed : mldsa.keccak.Xof)
  (x : Slice Std.I64) (zero : Slice dealt.fp.Fp) (d : glaze.draw.Draw)
  (y : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (masked : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (tries : Std.Usize)
  (h : zeroize.Zeroizing (Array Std.U8 64#usize)) (pass : Bool) :
  Result (glaze.draw.Draw × (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (Array
    Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (d1, y1, masked1, z1, tries1, h1, pass1) =>
      dealt.relation.rows.draw_loop0.body scale fixed x zero d1 y1 masked1 z1
      tries1 h1 pass1)
    (d, y, masked, z, tries, h, pass)

/-- [glaze_helped::dealt::relation::rows::draw]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.draw
  (scale : dealt.relation.rows.Scale) (fixed : mldsa.keccak.Xof)
  (x : Slice Std.I64) (zero : Slice dealt.fp.Fp) (d : glaze.draw.Draw) :
  Result ((core.result.Result dealt.relation.rows.Drawn pingo.Abort) ×
    glaze.draw.Draw)
  := do
  let v ←
    alloc.vec.from_elem core.clone.CloneI64 0#i64 dealt.relation.rows.ROWS
  let y ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let i ← dealt.fp.BYTES * dealt.relation.rows.ROWS
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i
  let masked ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    alloc.vec.from_elem core.clone.CloneU32 0#u32 dealt.relation.rows.ROWS
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
  let a := Array.repeat 64#usize 0#u8
  let h ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (d1, masked1, z1, h1, pass) ←
    dealt.relation.rows.draw_loop0 scale fixed x zero d y masked z 0#usize h
      false
  if pass
  then
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let s := alloc.vec.Vec.deref v3
    ct.open_slice core.marker.CopyU32 s
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s1 := alloc.vec.Vec.deref v4
    ct.open_slice core.marker.CopyU8 s1
    let i1 ← dealt.relation.rows.Scale.len scale
    let sums := alloc.vec.Vec.with_capacity Std.U8 i1
    let v5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let s2 := alloc.vec.Vec.deref v5
    let sums1 ← pingo.wire.pack s2 scale.bits sums
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) masked1
    let s3 := alloc.vec.Vec.deref v6
    let v7 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) h1
    let a2 ←
      ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a1
    ok (core.result.Result.Ok { masked := v7, sums := sums1, h := a2 }, d1)
  else ok (core.result.Result.Err pingo.Abort.Own, d1)

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Scale}::read]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.Scale.read_loop.body
  (i : Std.I64) (values : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × Bool) ((alloc.vec.Vec Std.I64) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, fine))
  | some t =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values t
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← 46#i64 * i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        values t
    let i5 ← lift (UScalar.hcast .I64 i4)
    let i6 ← 23#i64 * i
    let i7 ← i5 - i6
    let out1 ← alloc.vec.Vec.push out i7
    ok (cont (iter1, out1, fine && (i2 <= i3)))

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Scale}::read]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.Scale.read_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.I64)
  (values : alloc.vec.Vec Std.U32) (out : alloc.vec.Vec Std.I64) (fine : Bool)
  :
  Result ((alloc.vec.Vec Std.I64) × Bool)
  := do
  loop
    (fun (iter1, out1, fine1) => dealt.relation.rows.Scale.read_loop.body i
      values iter1 out1 fine1)
    (iter, out, fine)

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Scale}::read]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Scale.read
  (self : dealt.relation.rows.Scale) (bytes : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.I64) pingo.Abort)
  := do
  let r ← pingo.wire.unpack bytes self.bits dealt.relation.rows.ROWS
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := alloc.vec.Vec.with_capacity Std.I64 dealt.relation.rows.ROWS
    let (out1, fine) ←
      dealt.relation.rows.Scale.read_loop
        { start := 0#usize, «end» := dealt.relation.rows.ROWS } self.b0 val out
        true
    if fine
    then ok (core.result.Result.Ok out1)
    else ok (core.result.Result.Err pingo.Abort.Test)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.I64) (core.convert.FromSame pingo.Abort) residual

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Halves}::sum]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.Halves.sum_loop.body
  (row : Slice Std.I32) (x : Slice Std.I64) (y : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (low : Std.I64) (high : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I64 × Std.I64)
    (Std.I64 × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (low, high))
  | some i =>
    let i1 ← Slice.index_usize row i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← Slice.index_usize x i
    let i4 ← lift (core.num.I64.wrapping_mul i2 i3)
    let low1 ← lift (core.num.I64.wrapping_add low i4)
    let i5 ← Slice.index_usize row i
    let i6 ← lift (IScalar.cast .I64 i5)
    let i7 ← Slice.index_usize y i
    let i8 ← lift (core.num.I64.wrapping_mul i6 i7)
    let high1 ← lift (core.num.I64.wrapping_add high i8)
    ok (cont (iter1, low1, high1))

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Halves}::sum]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.Halves.sum_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.I32)
  (x : Slice Std.I64) (y : Slice Std.I64) (low : Std.I64) (high : Std.I64) :
  Result (Std.I64 × Std.I64)
  := do
  loop
    (fun (iter1, low1, high1) => dealt.relation.rows.Halves.sum_loop.body row x
      y iter1 low1 high1)
    (iter, low, high)

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Halves}::sum]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Halves.sum
  (self : dealt.relation.rows.Halves) (row : Slice Std.I32) :
  Result dealt.fp.Fp
  := do
  let (v, v1) := self
  let i := Slice.len row
  let x ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64)
      v { «end» := i }
  let i1 := Slice.len row
  let y ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64)
      v1 { «end» := i1 }
  let i2 := Slice.len row
  let (low, high) ←
    dealt.relation.rows.Halves.sum_loop { start := 0#usize, «end» := i2 } row x
      y 0#i64 0#i64
  let i3 ← lift (IScalar.cast .I128 high)
  let i4 ← i3 <<< 40#i32
  let i5 ← lift (IScalar.cast .I128 low)
  let i6 ← lift (core.num.I128.wrapping_add i4 i5)
  dealt.fp.Fp.signed i6

/-- [glaze_helped::dealt::relation::rows::{impl core::ops::drop::Drop for glaze_helped::dealt::relation::rows::Halves}::drop]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Halves.Insts.CoreOpsDropDrop.drop
  (self : dealt.relation.rows.Halves) : Result dealt.relation.rows.Halves := do
  let (v, v1) := self
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes) v1
  ok (v2, v3)

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Halves}::new]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.Halves.new_loop.body
  (x : Slice dealt.fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec Std.I64) (v1 : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64) × (alloc.vec.Vec Std.I64)) ((alloc.vec.Vec Std.I64) ×
    (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let f ← Slice.index_usize x i
    let i1 ← dealt.fp.Fp.value f
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← 1#u64 <<< 40#i32
    let i4 ← i3 - 1#u64
    let i5 ← lift (i2 &&& i4)
    let i6 ← lift (UScalar.hcast .I64 i5)
    let v2 ← alloc.vec.Vec.push v i6
    let f1 ← Slice.index_usize x i
    let i7 ← dealt.fp.Fp.value f1
    let i8 ← i7 >>> 40#i32
    let i9 ← lift (UScalar.hcast .I64 i8)
    let v3 ← alloc.vec.Vec.push v1 i9
    ok (cont (iter1, v2, v3))

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Halves}::new]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.Halves.new_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice dealt.fp.Fp)
  (v : alloc.vec.Vec Std.I64) (v1 : alloc.vec.Vec Std.I64) :
  Result ((alloc.vec.Vec Std.I64) × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, v2, v3) => dealt.relation.rows.Halves.new_loop.body x iter1 v2
      v3)
    (iter, v, v1)

/-- [glaze_helped::dealt::relation::rows::{glaze_helped::dealt::relation::rows::Halves}::new]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Halves.new
  (x : Slice dealt.fp.Fp) : Result dealt.relation.rows.Halves := do
  let i := Slice.len x
  let v := alloc.vec.Vec.with_capacity Std.I64 i
  let i1 := Slice.len x
  let v1 := alloc.vec.Vec.with_capacity Std.I64 i1
  let i2 := Slice.len x
  let (v2, v3) ←
    dealt.relation.rows.Halves.new_loop { start := 0#usize, «end» := i2 } x v
      v1
  ok (v2, v3)

/-- [glaze_helped::dealt::relation::rows::gaps]: loop body 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.relation.rows.gaps_loop.body
  (y : Slice dealt.fp.Fp) (z : Slice Std.I64)
  (halves : dealt.relation.rows.Halves) (iter : core.ops.range.Range Std.Usize)
  (e : dealt.relation.rows.Entries) (row : alloc.vec.Vec Std.I32)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    dealt.relation.rows.Entries × (alloc.vec.Vec Std.I32) × (zeroize.Zeroizing
    (alloc.vec.Vec dealt.fp.Fp))) (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let (e1, s1) ← dealt.relation.rows.Entries.row e s
    let (v, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) out
    let f ← Slice.index_usize y t
    let row1 := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref row1
    let f1 ← dealt.relation.rows.Halves.sum halves s2
    let f2 ← dealt.fp.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let i ← Slice.index_usize z t
    let i1 ← lift (IScalar.cast .I128 i)
    let f3 ← dealt.fp.Fp.signed i1
    let f4 ← dealt.fp.Fp.Insts.CoreOpsArithSubFpFp.sub f2 f3
    let v1 ← alloc.vec.Vec.push v f4
    let out1 := deref_mut_back1 v1
    ok (cont (iter1, e1, row1, out1))

/-- [glaze_helped::dealt::relation::rows::gaps]: loop 0:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.relation.rows.gaps_loop
  (iter : core.ops.range.Range Std.Usize) (y : Slice dealt.fp.Fp)
  (z : Slice Std.I64) (e : dealt.relation.rows.Entries)
  (halves : dealt.relation.rows.Halves) (row : alloc.vec.Vec Std.I32)
  (out : zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec dealt.fp.Fp))
  := do
  loop
    (fun (iter1, e1, row1, out1) => dealt.relation.rows.gaps_loop.body y z
      halves iter1 e1 row1 out1)
    (iter, e, row, out)

/-- [glaze_helped::dealt::relation::rows::gaps]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.gaps
  (fixed : mldsa.keccak.Xof) (masked : Slice Std.U8) (x : Slice dealt.fp.Fp)
  (y : Slice dealt.fp.Fp) (z : Slice Std.I64) :
  Result ((Array Std.U8 64#usize) × (zeroize.Zeroizing (alloc.vec.Vec
    dealt.fp.Fp)))
  := do
  let p ← dealt.relation.rows.Entries.new fixed masked
  let halves ← dealt.relation.rows.Halves.new x
  let (h, e) := p
  let i := Slice.len x
  let row ← alloc.vec.from_elem core.clone.CloneI32 0#i32 i
  let v := alloc.vec.Vec.with_capacity dealt.fp.Fp dealt.relation.rows.ROWS
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes)) v
  let out1 ←
    dealt.relation.rows.gaps_loop
      { start := 0#usize, «end» := dealt.relation.rows.ROWS } y z e halves row
      out
  ok (h, out1)

/-- [glaze_helped::dealt::relation::rows::{impl core::clone::Clone for glaze_helped::dealt::relation::rows::Scale}::clone]:
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
def _root_.glaze_helped.dealt.relation.rows.Scale.Insts.CoreCloneClone.clone
  (self : dealt.relation.rows.Scale) : Result dealt.relation.rows.Scale := do
  ok self

/-- Trait implementation: [glaze_helped::dealt::relation::rows::{impl core::clone::Clone for glaze_helped::dealt::relation::rows::Scale}]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.rows.Scale.Insts.CoreCloneClone : core.clone.Clone
  dealt.relation.rows.Scale := {
  clone := dealt.relation.rows.Scale.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_helped::dealt::relation::rows::{impl core::marker::Copy for glaze_helped::dealt::relation::rows::Scale}]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.rows.Scale.Insts.CoreMarkerCopy : core.marker.Copy
  dealt.relation.rows.Scale := {
  cloneInst := dealt.relation.rows.Scale.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_helped::dealt::relation::rows::{impl core::ops::drop::Drop for glaze_helped::dealt::relation::rows::Entries}]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.rows.Entries.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  dealt.relation.rows.Entries := {
  drop := dealt.relation.rows.Entries.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [glaze_helped::dealt::relation::rows::{impl core::ops::drop::Drop for glaze_helped::dealt::relation::rows::Halves}]
    Source: 'glaze/helped/src/dealt/relation/rows.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.relation.rows.Halves.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  dealt.relation.rows.Halves := {
  drop := dealt.relation.rows.Halves.Insts.CoreOpsDropDrop.drop
}

end glaze_helped
