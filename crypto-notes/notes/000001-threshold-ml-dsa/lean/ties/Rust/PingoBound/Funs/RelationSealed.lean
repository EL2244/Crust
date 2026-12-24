-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- [pingo::relation::sealed::fold]: loop body 1:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.sealed.fold_loop0_loop0.body
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fe) (v1 : alloc.vec.Vec field.Fe) (at0 : field.Fe)
  (at2 : field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe) ((alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe × field.Fe))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, at0, at2))
  | some i =>
    let i1 ← m + i
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i1
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i
    let dx ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f f1
    let i2 ← m + i
    let f2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1
        i2
    let f3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1 i
    let dy ← field.Fe.Insts.CoreOpsArithSubFeFe.sub f2 f3
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1 i
    let f6 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f4 f5
    let at01 ← field.Fe.Insts.CoreOpsArithAddFeFe.add at0 f6
    let i3 ← m + i
    let f7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i3
    let f8 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f7 dx
    let i4 ← m + i
    let f9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1
        i4
    let f10 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f9 dy
    let f11 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul f8 f10
    let at21 ← field.Fe.Insts.CoreOpsArithAddFeFe.add at2 f11
    let i5 ← m + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v i5
    let i6 ← m + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v1 i6
    let v2 := index_mut_back1 dy
    let v3 := index_mut_back dx
    ok (cont (iter1, v3, v2, at01, at21))

/-- [pingo::relation::sealed::fold]: loop 1:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop]
def _root_.pingo.relation.sealed.fold_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  (v1 : alloc.vec.Vec field.Fe) (m : Std.Usize) (at0 : field.Fe)
  (at2 : field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe) × field.Fe ×
    field.Fe)
  := do
  loop
    (fun (iter1, v2, v3, at01, at21) => relation.sealed.fold_loop0_loop0.body m
      iter1 v2 v3 at01 at21)
    (iter, v, v1, at0, at2)

/-- [pingo::relation::sealed::fold]: loop body 2:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.sealed.fold_loop0_loop1.body
  (m : Std.Usize) (coin1 : field.Fe) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fe) (v1 : alloc.vec.Vec field.Fe) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe)) ((alloc.vec.Vec field.Fe) ×
    (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i
    let i1 ← m + i
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v i1
    let f2 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul coin1 f1
    let f3 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f f2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v i
    let f4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1 i
    let i2 ← m + i
    let f5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v1
        i2
    let f6 ← field.Fe.Insts.CoreOpsArithMulFeFe.mul coin1 f5
    let f7 ← field.Fe.Insts.CoreOpsArithAddFeFe.add f4 f6
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice field.Fe)
        v1 i
    let v2 := index_mut_back1 f7
    let v3 := index_mut_back f3
    ok (cont (iter1, v3, v2))

/-- [pingo::relation::sealed::fold]: loop 2:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop]
def _root_.pingo.relation.sealed.fold_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  (v1 : alloc.vec.Vec field.Fe) (m : Std.Usize) (coin1 : field.Fe) :
  Result ((alloc.vec.Vec field.Fe) × (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, v2, v3) => relation.sealed.fold_loop0_loop1.body m coin1 iter1
      v2 v3)
    (iter, v, v1)

/-- [pingo::relation::sealed::fold]: loop body 0:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.sealed.fold_loop0.body
  (fold : Slice field.Fe) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec field.Fe) (v1 : alloc.vec.Vec field.Fe)
  (h : Array Std.U8 64#usize)
  (out : zeroize.Zeroizing (Array field.Fe 19#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Fe) × (alloc.vec.Vec field.Fe) × (Array Std.U8 64#usize) ×
    (zeroize.Zeroizing (Array field.Fe 19#usize))) ((alloc.vec.Vec field.Fe) ×
    (Array Std.U8 64#usize) × (zeroize.Zeroizing (Array field.Fe 19#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, h, out))
  | some l =>
    let i ← l + 1#usize
    let i1 ← relation.WIDTH
    let m ← i1 >>> i
    let (v2, v3, at0, at2) ←
      relation.sealed.fold_loop0_loop0 { start := 0#usize, «end» := m } v v1 m
        field.Fe.ZERO field.Fe.ZERO
    let i2 ← 2#usize * l
    let f ← Slice.index_usize fold i2
    let f1 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub at0 f
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 19#usize field.Fe.Insts.ZeroizeZeroize) out
    let i3 ← 2#usize * l
    let a1 ← Array.update a i3 f1
    let i4 ← 2#usize * l
    let i5 ← i4 + 1#usize
    let f2 ← Slice.index_usize fold i5
    let f3 ← field.Fe.Insts.CoreOpsArithSubFeFe.sub at2 f2
    let out1 := deref_mut_back a1
    let (a2, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 19#usize field.Fe.Insts.ZeroizeZeroize)
        out1
    let i6 ← 2#usize * l
    let i7 ← i6 + 1#usize
    let a3 ← Array.update a2 i7 f3
    let out2 := deref_mut_back1 a3
    let a4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 19#usize field.Fe.Insts.ZeroizeZeroize)
        out2
    let i8 ← 2#usize * l
    let f4 ← Array.index_usize a4 i8
    let a5 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 19#usize field.Fe.Insts.ZeroizeZeroize)
        out2
    let i9 ← 2#usize * l
    let i10 ← i9 + 1#usize
    let f5 ← Array.index_usize a5 i10
    let (coin1, h1) ← relation.level l h f4 f5
    let (v4, v5) ←
      relation.sealed.fold_loop0_loop1 { start := 0#usize, «end» := m } v2 v3 m
        coin1
    ok (cont (iter1, v4, v5, h1, out2))

/-- [pingo::relation::sealed::fold]: loop 0:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop]
def _root_.pingo.relation.sealed.fold_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec field.Fe)
  (v1 : alloc.vec.Vec field.Fe) (h : Array Std.U8 64#usize)
  (fold : Slice field.Fe) (out : zeroize.Zeroizing (Array field.Fe 19#usize)) :
  Result ((alloc.vec.Vec field.Fe) × (Array Std.U8 64#usize) ×
    (zeroize.Zeroizing (Array field.Fe 19#usize)))
  := do
  loop
    (fun (iter1, v2, v3, h1, out1) => relation.sealed.fold_loop0.body fold
      iter1 v2 v3 h1 out1)
    (iter, v, v1, h, out)

/-- [pingo::relation::sealed::fold]:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
def _root_.pingo.relation.sealed.fold
  (c : relation.Claim) (h : Array Std.U8 64#usize) (fold : Slice field.Fe) :
  Result (zeroize.Zeroizing (Array field.Fe 19#usize))
  := do
  let i ← relation.WIDTH
  let v ←
    alloc.vec.Vec.resize field.Fe.Insts.CoreCloneClone c.x i field.Fe.ZERO
  let i1 ← relation.WIDTH
  let v1 ←
    alloc.vec.Vec.resize field.Fe.Insts.CoreCloneClone c.y i1 field.Fe.ZERO
  let a := Array.repeat 19#usize field.Fe.ZERO
  let out ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 19#usize
      field.Fe.Insts.ZeroizeZeroize) a
  let (v2, h1, out1) ←
    relation.sealed.fold_loop0 { start := 0#usize, «end» := relation.LEVELS } v
      v1 h fold out
  let f ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice field.Fe) v2
      0#usize
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize 19#usize field.Fe.Insts.ZeroizeZeroize) out1
  let i2 ← 2#usize * relation.LEVELS
  let a2 ← Array.update a1 i2 f
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) h1
  ok (deref_mut_back a2)

/-- [pingo::relation::sealed::prove]: loop body 0:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.sealed.prove_loop0.body
  (a : Array Std.I64 128#usize) (iter : core.ops.range.Range Std.Usize)
  (kappa : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kappa)
  | some t =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize)
        kappa
    let i ← Array.index_usize a t
    let i1 ← lift (IScalar.cast .I128 i)
    let f ← field.Fe.signed i1
    let v1 ← alloc.vec.Vec.push v f
    let kappa1 := deref_mut_back v1
    ok (cont (iter1, kappa1))

/-- [pingo::relation::sealed::prove]: loop 0:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop]
def _root_.pingo.relation.sealed.prove_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 128#usize)
  (kappa : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, kappa1) => relation.sealed.prove_loop0.body a iter1 kappa1)
    (iter, kappa)

/-- [pingo::relation::sealed::prove]: loop body 1:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop_body]
def _root_.pingo.relation.sealed.prove_loop1.body
  (a : Array Std.U16 13#usize) (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec field.Fe))) (zeroize.Zeroizing (alloc.vec.Vec field.Fe)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) sums
    let i ← Array.index_usize a l
    let i1 ← lift (UScalar.cast .U64 i)
    let f ← field.Fe.small i1
    let v1 ← alloc.vec.Vec.push v f
    let sums1 := deref_mut_back v1
    ok (cont (iter1, sums1))

/-- [pingo::relation::sealed::prove]: loop 1:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
@[rust_loop]
def _root_.pingo.relation.sealed.prove_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U16 13#usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec field.Fe))
  := do
  loop
    (fun (iter1, sums1) => relation.sealed.prove_loop1.body a iter1 sums1)
    (iter, sums)

/-- [pingo::relation::sealed::prove]:
    Source: 'glaze/shared/src/relation/sealed.rs' -/
def _root_.pingo.relation.sealed.prove
  (d : params.Derived) (st : relation.Statement) (w : relation.Witness)
  (entries : Slice Std.I128) (masked : Slice Std.I128) (fold : Slice field.Fe)
  :
  Result (zeroize.Zeroizing (Array field.Fe 19#usize))
  := do
  let v ← relation.as_bytes masked
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v1
  let (h, b) ← relation.first st s
  let b1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) b
  let v2 ← relation.lift entries
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) v2
  let s1 ← lift (Array.to_slice w.kappa)
  let i := Slice.len s1
  let v3 := alloc.vec.Vec.with_capacity field.Fe i
  let kappa ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) v3
  let s2 ← lift (Array.to_slice w.sums)
  let i1 := Slice.len s2
  let v4 := alloc.vec.Vec.with_capacity field.Fe i1
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      field.Fe.Insts.ZeroizeZeroize) v4
  let s3 ← lift (Array.to_slice w.kappa)
  let i2 := Slice.len s3
  let kappa1 ←
    relation.sealed.prove_loop0 { start := 0#usize, «end» := i2 } w.kappa kappa
  let s4 ← lift (Array.to_slice w.sums)
  let i3 := Slice.len s4
  let sums1 ←
    relation.sealed.prove_loop1 { start := 0#usize, «end» := i3 } w.sums sums
  let v5 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) b1
  let s5 := alloc.vec.Vec.deref v5
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) x
  let s6 := alloc.vec.Vec.deref v6
  let v7 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) kappa1
  let s7 := alloc.vec.Vec.deref v7
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize field.Fe.Insts.ZeroizeZeroize) sums1
  let s8 := alloc.vec.Vec.deref v8
  let i4 ← 2#usize * relation.LEVELS
  let f ← Slice.index_usize fold i4
  let c ← relation.claim d st s5 s6 s7 s8 f
  relation.sealed.fold c h fold

end pingo
