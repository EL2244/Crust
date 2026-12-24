-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealt.Types
import Rust.PingoHelpedDealt.Funs.DealtFp
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- [glaze_helped::dealt::fold::{impl core::ops::drop::Drop for glaze_helped::dealt::fold::Claim}::drop]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.Claim.Insts.CoreOpsDropDrop.drop
  (self : dealt.fold.Claim) : Result dealt.fold.Claim := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) self.x
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes) self.y
  let e ←
    zeroize.Zeroize.Blanket.zeroize dealt.fp.Ext.Insts.ZeroizeDefaultIsZeroes
      self.z
  ok { x := v, y := v1, z := e }

/-- Trait implementation: [glaze_helped::dealt::fold::{impl core::ops::drop::Drop for glaze_helped::dealt::fold::Claim}]
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[reducible]
def _root_.glaze_helped.dealt.fold.Claim.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  dealt.fold.Claim := {
  drop := dealt.fold.Claim.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_helped::dealt::fold::{glaze_helped::dealt::fold::Claim}::new]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.Claim.new (levels : Std.Usize) : Result dealt.fold.Claim := do
  let i ← 1#usize <<< levels
  let v := alloc.vec.Vec.with_capacity dealt.fp.Ext i
  let i1 ← 1#usize <<< levels
  let v1 := alloc.vec.Vec.with_capacity dealt.fp.Ext i1
  ok { x := v, y := v1, z := dealt.fp.Ext.ZERO }

/-- [glaze_helped::dealt::fold::{glaze_helped::dealt::fold::Claim}::push]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.Claim.push
  (self : dealt.fold.Claim) (x : dealt.fp.Fp) (y : dealt.fp.Ext) :
  Result dealt.fold.Claim
  := do
  let e ← dealt.fp.Ext.of x
  let v ← alloc.vec.Vec.push self.x e
  let v1 ← alloc.vec.Vec.push self.y y
  ok { self with x := v, y := v1 }

/-- [glaze_helped::dealt::fold::{glaze_helped::dealt::fold::Claim}::close]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.Claim.close
  (self : dealt.fold.Claim) (x : dealt.fp.Ext) : Result dealt.fold.Claim := do
  let v ← alloc.vec.Vec.push self.x x
  let v1 ← alloc.vec.Vec.push self.y dealt.fp.Ext.ZERO
  ok { self with x := v, y := v1 }

/-- [glaze_helped::dealt::fold::bytes]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.bytes (x : dealt.fp.Ext) : Result (alloc.vec.Vec Std.U8) := do
  let out := alloc.vec.Vec.with_capacity Std.U8 dealt.fp.EXT_BYTES
  dealt.fp.Ext.encode x out

/-- [glaze_helped::dealt::fold::put]: loop body 0:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.put_loop.body
  (values : Slice dealt.fp.Ext) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let e ← Slice.index_usize values i
    let out1 ← dealt.fp.Ext.encode e out
    ok (cont (iter1, out1))

/-- [glaze_helped::dealt::fold::put]: loop 0:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.put_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice dealt.fp.Ext)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => dealt.fold.put_loop.body values iter1 out1)
    (iter, out)

/-- [glaze_helped::dealt::fold::put]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.put
  (values : Slice dealt.fp.Ext) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  dealt.fold.put_loop { start := 0#usize, «end» := i } values out

/-- [glaze_helped::dealt::fold::level]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.level
  (label : Str) (l : Std.Usize) (h : Array Std.U8 64#usize)
  (low : dealt.fp.Ext) (high : dealt.fp.Ext) :
  Result (dealt.fp.Ext × (Array Std.U8 64#usize))
  := do
  let i ← lift (UScalar.cast .U8 l)
  let i1 ← i + 1#u8
  let s ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) h ()
  let v ← dealt.fold.bytes low
  let s2 := alloc.vec.Vec.deref v
  let v1 ← dealt.fold.bytes high
  let s3 := alloc.vec.Vec.deref v1
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  let s5 ← pingo.hash.xof label s4
  let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut h)
  let (s7, s8) ← mldsa.keccak.Stream.squeeze s5 s6
  let (e, _) ← dealt.fp.Ext.draw s7
  let h1 := to_slice_mut_back s8
  ok (e, h1)

/-- [glaze_helped::dealt::fold::prove]: loop body 1:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.prove_loop0_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec dealt.fp.Ext) (v1 : alloc.vec.Vec dealt.fp.Ext)
  (at0 : dealt.fp.Ext) (at2 : dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Ext) × (alloc.vec.Vec dealt.fp.Ext) × dealt.fp.Ext × dealt.fp.Ext)
    ((alloc.vec.Vec dealt.fp.Ext) × (alloc.vec.Vec dealt.fp.Ext) × dealt.fp.Ext
    × dealt.fp.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, at0, at2))
  | some i =>
    let i1 ← m + i
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v i1
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v i
    let dx ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e e1
    let i2 ← m + i
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v1 i2
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v1 i
    let dy ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e2 e3
    let e4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v i
    let e5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v1 i
    let e6 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e4 e5
    let at01 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add at0 e6
    let i3 ← m + i
    let e7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v i3
    let e8 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e7 dx
    let i4 ← m + i
    let e9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v1 i4
    let e10 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e9 dy
    let e11 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e8 e10
    let at21 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add at2 e11
    let i5 ← m + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Ext) v i5
    let i6 ← m + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Ext) v1 i6
    let v2 := index_mut_back1 dy
    let v3 := index_mut_back dx
    ok (cont (iter1, v3, v2, at01, at21))

/-- [glaze_helped::dealt::fold::prove]: loop 1:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.prove_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Ext)
  (v1 : alloc.vec.Vec dealt.fp.Ext) (m : Std.Usize) (at0 : dealt.fp.Ext)
  (at2 : dealt.fp.Ext) :
  Result ((alloc.vec.Vec dealt.fp.Ext) × (alloc.vec.Vec dealt.fp.Ext) ×
    dealt.fp.Ext × dealt.fp.Ext)
  := do
  loop
    (fun (iter1, v2, v3, at01, at21) => dealt.fold.prove_loop0_loop0.body m
      iter1 v2 v3 at01 at21)
    (iter, v, v1, at0, at2)

/-- [glaze_helped::dealt::fold::prove]: loop body 2:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.prove_loop0_loop1.body
  (m : Std.Usize) (coin : dealt.fp.Ext) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec dealt.fp.Ext) (v1 : alloc.vec.Vec dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Ext) × (alloc.vec.Vec dealt.fp.Ext)) ((alloc.vec.Vec dealt.fp.Ext)
    × (alloc.vec.Vec dealt.fp.Ext)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v i
    let i1 ← m + i
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v i1
    let e2 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul coin e1
    let e3 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e e2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Ext) v i
    let e4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v1 i
    let i2 ← m + i
    let e5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v1 i2
    let e6 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul coin e5
    let e7 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e4 e6
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Ext) v1 i
    let v2 := index_mut_back1 e7
    let v3 := index_mut_back e3
    ok (cont (iter1, v3, v2))

/-- [glaze_helped::dealt::fold::prove]: loop 2:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.prove_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Ext)
  (v1 : alloc.vec.Vec dealt.fp.Ext) (m : Std.Usize) (coin : dealt.fp.Ext) :
  Result ((alloc.vec.Vec dealt.fp.Ext) × (alloc.vec.Vec dealt.fp.Ext))
  := do
  loop
    (fun (iter1, v2, v3) => dealt.fold.prove_loop0_loop1.body m coin iter1 v2
      v3)
    (iter, v, v1)

/-- [glaze_helped::dealt::fold::prove]: loop body 0:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.prove_loop0.body
  (label : Str) (levels : Std.Usize) (masks : Slice dealt.fp.Fp)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Ext)
  (v1 : alloc.vec.Vec dealt.fp.Ext) (h : Array Std.U8 64#usize)
  (out : alloc.vec.Vec dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Ext) × (alloc.vec.Vec dealt.fp.Ext) × (Array Std.U8 64#usize) ×
    (alloc.vec.Vec dealt.fp.Ext)) ((alloc.vec.Vec dealt.fp.Ext) ×
    (alloc.vec.Vec dealt.fp.Ext)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, out))
  | some l =>
    let i ← levels - l
    let i1 ← i - 1#usize
    let m ← 1#usize <<< i1
    let (v2, v3, at0, at2) ←
      dealt.fold.prove_loop0_loop0 { start := 0#usize, «end» := m } v v1 m
        dealt.fp.Ext.ZERO dealt.fp.Ext.ZERO
    let i2 ← 6#usize * l
    let e ← dealt.fp.Ext.at masks i2
    let e1 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub at0 e
    let e2 ← ct.open dealt.fp.Ext.Insts.CoreMarkerCopy e1
    let out1 ← alloc.vec.Vec.push out e2
    let i3 ← 6#usize * l
    let i4 ← i3 + 3#usize
    let e3 ← dealt.fp.Ext.at masks i4
    let e4 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub at2 e3
    let e5 ← ct.open dealt.fp.Ext.Insts.CoreMarkerCopy e4
    let out2 ← alloc.vec.Vec.push out1 e5
    let i5 ← 2#usize * l
    let e6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        out2 i5
    let i6 ← 2#usize * l
    let i7 ← i6 + 1#usize
    let e7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        out2 i7
    let (coin, h1) ← dealt.fold.level label l h e6 e7
    let (v4, v5) ←
      dealt.fold.prove_loop0_loop1 { start := 0#usize, «end» := m } v2 v3 m
        coin
    ok (cont (iter1, v4, v5, h1, out2))

/-- [glaze_helped::dealt::fold::prove]: loop 0:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.prove_loop0
  (iter : core.ops.range.Range Std.Usize) (label : Str) (levels : Std.Usize)
  (v : alloc.vec.Vec dealt.fp.Ext) (v1 : alloc.vec.Vec dealt.fp.Ext)
  (h : Array Std.U8 64#usize) (masks : Slice dealt.fp.Fp)
  (out : alloc.vec.Vec dealt.fp.Ext) :
  Result ((alloc.vec.Vec dealt.fp.Ext) × (alloc.vec.Vec dealt.fp.Ext))
  := do
  loop
    (fun (iter1, v2, v3, h1, out1) => dealt.fold.prove_loop0.body label levels
      masks iter1 v2 v3 h1 out1)
    (iter, v, v1, h, out)

/-- [glaze_helped::dealt::fold::prove]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.prove
  (label : Str) (levels : Std.Usize) (c : dealt.fold.Claim)
  (h : Array Std.U8 64#usize) (masks : Slice dealt.fp.Fp) :
  Result (alloc.vec.Vec dealt.fp.Ext)
  := do
  let i ← 1#usize <<< levels
  let v ←
    alloc.vec.Vec.resize dealt.fp.Ext.Insts.CoreCloneClone c.x i
      dealt.fp.Ext.ZERO
  let i1 ← 1#usize <<< levels
  let v1 ←
    alloc.vec.Vec.resize dealt.fp.Ext.Insts.CoreCloneClone c.y i1
      dealt.fp.Ext.ZERO
  let i2 ← 2#usize * levels
  let i3 ← i2 + 1#usize
  let out := alloc.vec.Vec.with_capacity dealt.fp.Ext i3
  let (v2, out1) ←
    dealt.fold.prove_loop0 { start := 0#usize, «end» := levels } label levels v
      v1 h masks out
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext) v2
      0#usize
  let e1 ← ct.open dealt.fp.Ext.Insts.CoreMarkerCopy e
  alloc.vec.Vec.push out1 e1

/-- [glaze_helped::dealt::fold::point]: loop body 0:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.point_loop0.body
  (label : Str) (sent : Slice dealt.fp.Ext) (masks : Slice dealt.fp.Fp)
  (half : dealt.fp.Fp) (two : dealt.fp.Ext)
  (iter : core.ops.range.Range Std.Usize) (h : Array Std.U8 64#usize)
  (coins : alloc.vec.Vec dealt.fp.Ext) (z : dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × (alloc.vec.Vec dealt.fp.Ext) × dealt.fp.Ext) ((Array Std.U8
    64#usize) × (alloc.vec.Vec dealt.fp.Ext) × dealt.fp.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (h, coins, z))
  | some l =>
    let i ← 2#usize * l
    let e ← Slice.index_usize sent i
    let i1 ← 2#usize * l
    let i2 ← i1 + 1#usize
    let e1 ← Slice.index_usize sent i2
    let (t, h1) ← dealt.fold.level label l h e e1
    let i3 ← 2#usize * l
    let e2 ← Slice.index_usize sent i3
    let i4 ← 6#usize * l
    let e3 ← dealt.fp.Ext.at masks i4
    let at0 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e2 e3
    let i5 ← 2#usize * l
    let i6 ← i5 + 1#usize
    let e4 ← Slice.index_usize sent i6
    let i7 ← 6#usize * l
    let i8 ← i7 + 3#usize
    let e5 ← dealt.fp.Ext.at masks i8
    let at2 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e4 e5
    let t1 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub t dealt.fp.Ext.ONE
    let t2 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub t two
    let e6 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul t1 t2
    let e7 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e6 at0
    let e8 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul t t1
    let e9 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e8 at2
    let e10 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e7 e9
    let e11 ← dealt.fp.Ext.scale e10 half
    let e12 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul t t2
    let e13 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub z at0
    let e14 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e12 e13
    let z1 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e11 e14
    let coins1 ← alloc.vec.Vec.push coins t
    ok (cont (iter1, h1, coins1, z1))

/-- [glaze_helped::dealt::fold::point]: loop 0:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.point_loop0
  (iter : core.ops.range.Range Std.Usize) (label : Str)
  (h : Array Std.U8 64#usize) (sent : Slice dealt.fp.Ext)
  (masks : Slice dealt.fp.Fp) (half : dealt.fp.Fp) (two : dealt.fp.Ext)
  (coins : alloc.vec.Vec dealt.fp.Ext) (z : dealt.fp.Ext) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec dealt.fp.Ext) ×
    dealt.fp.Ext)
  := do
  loop
    (fun (iter1, h1, coins1, z1) => dealt.fold.point_loop0.body label sent
      masks half two iter1 h1 coins1 z1)
    (iter, h, coins, z)

/-- [glaze_helped::dealt::fold::point]: loop body 2:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.point_loop1_loop0.body
  (m : Std.Usize) (coin : dealt.fp.Ext) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Ext)) (alloc.vec.Vec dealt.fp.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        weights i
    let e1 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e coin
    let i1 ← m + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Ext) weights i1
    let weights1 := index_mut_back e1
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        weights1 i
    let i2 ← m + i
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        weights1 i2
    let e4 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e2 e3
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        dealt.fp.Ext) weights1 i
    let weights2 := index_mut_back1 e4
    ok (cont (iter1, weights2))

/-- [glaze_helped::dealt::fold::point]: loop 2:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.point_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec dealt.fp.Ext) (m : Std.Usize) (coin : dealt.fp.Ext)
  :
  Result (alloc.vec.Vec dealt.fp.Ext)
  := do
  loop
    (fun (iter1, weights1) => dealt.fold.point_loop1_loop0.body m coin iter1
      weights1)
    (iter, weights)

/-- [glaze_helped::dealt::fold::point]: loop body 1:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.point_loop1.body
  (levels : Std.Usize) (coins : alloc.vec.Vec dealt.fp.Ext)
  (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec dealt.fp.Ext) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    dealt.fp.Ext)) (alloc.vec.Vec dealt.fp.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some s =>
    let m ← 1#usize <<< s
    let i ← levels - s
    let i1 ← i - 1#usize
    let coin ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        coins i1
    let weights1 ←
      dealt.fold.point_loop1_loop0 { start := 0#usize, «end» := m } weights m
        coin
    ok (cont (iter1, weights1))

/-- [glaze_helped::dealt::fold::point]: loop 1:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.point_loop1
  (iter : core.ops.range.Range Std.Usize) (levels : Std.Usize)
  (coins : alloc.vec.Vec dealt.fp.Ext) (weights : alloc.vec.Vec dealt.fp.Ext) :
  Result (alloc.vec.Vec dealt.fp.Ext)
  := do
  loop
    (fun (iter1, weights1) => dealt.fold.point_loop1.body levels coins iter1
      weights1)
    (iter, weights)

/-- [glaze_helped::dealt::fold::point]: loop body 3:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop_body]
def _root_.glaze_helped.dealt.fold.point_loop2.body
  (v : alloc.vec.Vec dealt.fp.Ext) (v1 : alloc.vec.Vec dealt.fp.Ext)
  (weights : alloc.vec.Vec dealt.fp.Ext)
  (iter : core.ops.range.Range Std.Usize) (x : dealt.fp.Ext) (y : dealt.fp.Ext)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × dealt.fp.Ext ×
    dealt.fp.Ext) (dealt.fp.Ext × dealt.fp.Ext))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, y))
  | some p =>
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        weights p
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v p
    let f ← Array.index_usize e1 0#usize
    let e2 ← dealt.fp.Ext.scale e f
    let x1 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add x e2
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        weights p
    let e4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
        v1 p
    let e5 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e3 e4
    let y1 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add y e5
    ok (cont (iter1, x1, y1))

/-- [glaze_helped::dealt::fold::point]: loop 3:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
@[rust_loop]
def _root_.glaze_helped.dealt.fold.point_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec dealt.fp.Ext)
  (v1 : alloc.vec.Vec dealt.fp.Ext) (weights : alloc.vec.Vec dealt.fp.Ext)
  (x : dealt.fp.Ext) (y : dealt.fp.Ext) :
  Result (dealt.fp.Ext × dealt.fp.Ext)
  := do
  loop
    (fun (iter1, x1, y1) => dealt.fold.point_loop2.body v v1 weights iter1 x1
      y1)
    (iter, x, y)

/-- [glaze_helped::dealt::fold::point]:
    Source: 'glaze/helped/src/dealt/fold.rs' -/
def _root_.glaze_helped.dealt.fold.point
  (label : Str) (levels : Std.Usize) (c : dealt.fold.Claim)
  (h : Array Std.U8 64#usize) (sent : Slice dealt.fp.Ext)
  (masks : Slice dealt.fp.Fp) :
  Result dealt.fp.Ext
  := do
  let i ← dealt.fp.P
  let i1 ← core.num.U128.div_ceil i 2#u128
  let i2 ← lift (UScalar.hcast .I128 i1)
  let half ← dealt.fp.Fp.signed i2
  let f ← dealt.fp.Fp.small 2#u64
  let two ← dealt.fp.Ext.of f
  let coins := alloc.vec.Vec.with_capacity dealt.fp.Ext levels
  let (h1, coins1, z) ←
    dealt.fold.point_loop0 { start := 0#usize, «end» := levels } label h sent
      masks half two coins c.z
  let i3 ← 1#usize <<< levels
  let weights ←
    alloc.vec.from_elem dealt.fp.Ext.Insts.CoreCloneClone dealt.fp.Ext.ONE i3
  let weights1 ←
    dealt.fold.point_loop1 { start := 0#usize, «end» := levels } levels coins1
      weights
  let i4 := alloc.vec.Vec.len c.x
  let last ← i4 - 1#usize
  let e ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
      weights1 last
  let e1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice dealt.fp.Ext)
      c.x last
  let x ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul e e1
  let (x1, y) ←
    dealt.fold.point_loop2 { start := 0#usize, «end» := last } c.x c.y weights1
      x dealt.fp.Ext.ZERO
  let i5 ← 2#usize * levels
  let shown ← Slice.index_usize sent i5
  let i6 ← lift (UScalar.cast .U8 levels)
  let i7 ← i6 + 1#u8
  let s ← lift (Array.to_slice (Array.make 1#usize [ i7 ]))
  let s1 ← lift (Array.to_slice h1)
  let v ← dealt.fold.bytes shown
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← pingo.hash.xof label s3
  let (gamma, _) ← dealt.fp.Ext.draw s4
  let e2 ← dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub x1 shown
  let e3 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul gamma e2
  let e4 ← dealt.fp.Ext.Insts.CoreOpsArithMulExtExt.mul shown y
  let e5 ← dealt.fp.Ext.Insts.CoreOpsArithAddExtExt.add e3 e4
  dealt.fp.Ext.Insts.CoreOpsArithSubExtExt.sub e5 z

end glaze_helped
