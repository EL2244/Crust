-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
import Rust.RimeEarned.Funs.File
import Rust.RimeEarned.Funs.Params
import Rust.RimeEarned.Funs.View
import Rust.Std.Extra.AbsI16
import Rust.Std.Extra.IsqrtWords
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::steer::{impl core::clone::Clone for rime_earned::steer::Best}::clone]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.Best.Insts.CoreCloneClone.clone
  (self : steer.Best) : Result steer.Best := do
  ok self

/-- Trait implementation: [rime_earned::steer::{impl core::clone::Clone for rime_earned::steer::Best}]
    Source: 'rime-earned/src/steer.rs' -/
@[reducible]
def _root_.rime_earned.steer.Best.Insts.CoreCloneClone : core.clone.Clone steer.Best := {
  clone := steer.Best.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [rime_earned::steer::{impl core::marker::Copy for rime_earned::steer::Best}]
    Source: 'rime-earned/src/steer.rs' -/
@[reducible]
def _root_.rime_earned.steer.Best.Insts.CoreMarkerCopy : core.marker.Copy steer.Best := {
  cloneInst := steer.Best.Insts.CoreCloneClone
}

/-- [rime_earned::steer::phase]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.phase (x : Std.U32) : Result Std.U16 := do
  let i ← lift (core.convert.num.FromU64U32.from x)
  let i1 ← i * 65536#u64
  let i2 ← params.CELL / 2#u32
  let i3 ← lift (core.convert.num.FromU64U32.from i2)
  let i4 ← i1 + i3
  let i5 ← lift (core.convert.num.FromU64U32.from params.CELL)
  let i6 ← i4 / i5
  let i7 ← i6 % 65536#u64
  ok (UScalar.cast .U16 i7)

/-- [rime_earned::steer::phases]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.phases_loop.body
  (a : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i ← y / 256#usize
    if i = 1#usize
    then
      let i1 ← y % 256#usize
      let i2 ← Array.index_usize a i1
      let i3 ← mldsa.ring.Q - i2
      let i4 ← i3 % mldsa.ring.Q
      let i5 ← steer.phase i4
      let out1 ← alloc.vec.Vec.push out i5
      ok (cont (iter1, out1))
    else
      let i1 ← y % 256#usize
      let i2 ← Array.index_usize a i1
      let i3 ← steer.phase i2
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))

/-- [rime_earned::steer::phases]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.phases_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => steer.phases_loop.body a iter1 out1)
    (iter, out)

/-- [rime_earned::steer::phases]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.phases
  (a : Array Std.U32 256#usize) : Result (alloc.vec.Vec Std.U16) := do
  let out := alloc.vec.Vec.with_capacity Std.U16 768#usize
  steer.phases_loop { start := 0#usize, «end» := 768#usize } a out

/-- [rime_earned::steer::moments]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.moments_loop.body
  (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64)
  (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32)
  (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize)
  (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64)
  (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize)
  (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32)
  (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64)
  (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64)
  (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64)
  (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64)
  (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (iter : core.ops.range.Range Std.U32) (one : Std.U64) (two : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × Std.U64 × Std.U64)
    (Std.U64 × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done (one, two))
  | some b =>
    let i47 ← i9 - b
    let i48 ← core.cmp.Ord.min.trait_default core.cmp.OrdU32 b i47
    let i49 ← lift (UScalar.cast .U8 i48)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ i49 ]))
    let i50 ←
      view.score
        {
          number := i,
          kind := k,
          set := s,
          t := i1,
          n := i2,
          h := i3,
          b1 := i4,
          bw := i5,
          ba := i6,
          bb := i7,
          l0 := i8,
          l := i9,
          ratio := i10,
          fine := i11,
          m := i12,
          hw := i13,
          ha := i14,
          hb := i15,
          cw := i16,
          ca := i17,
          cb := i18,
          d0 := i19,
          cap := i20,
          s0 := i21,
          ng := i22,
          nk := i23,
          listed := i24,
          peak := i25,
          squares := i26,
          k := i27,
          price := i28,
          ceiling := i29,
          lm := i30,
          x1 := i31,
          x2 := i32,
          p1 := i33,
          p2 := i34,
          gam := i35,
          nb1 := i36,
          nb2 := i37,
          chi := i38,
          a1 := i39,
          a2 := i40,
          nr := i41,
          fm := i42,
          fe := i43,
          nc := i44,
          lv := i45,
          dl := i46,
          counts := v,
          sizes := v1
        } s1
    let s2 ← lift (core.convert.num.FromU64U32.from i50)
    let one1 ← one + s2
    let i51 ← s2 * s2
    let two1 ← two + i51
    ok (cont (iter1, one1, two1))

/-- [rime_earned::steer::moments]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.moments_loop
  (iter : core.ops.range.Range Std.U32) (i : Std.U8) (k : params.Kind)
  (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32)
  (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize)
  (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64)
  (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32)
  (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize)
  (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64)
  (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64)
  (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32)
  (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64)
  (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64)
  (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (one : Std.U64) (two : Std.U64) :
  Result (Std.U64 × Std.U64)
  := do
  loop
    (fun (iter1, one1, two1) => steer.moments_loop.body i k s i1 i2 i3 i4 i5 i6
      i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23 i24 i25
      i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41 i42 i43
      i44 i45 i46 v v1 iter1 one1 two1)
    (iter, one, two)

/-- [rime_earned::steer::moments]:
    Source: 'rime-earned/src/steer.rs' -/
@[reducible]
def _root_.rime_earned.steer.moments (row : params.Row) : Result (Std.U64 × Std.U64) := do
  steer.moments_loop { start := 0#u32, «end» := row.l } row.number row.kind
    row.set row.t row.n row.h row.b1 row.bw row.ba row.bb row.l0 row.l
    row.ratio row.fine row.m row.hw row.ha row.hb row.cw row.ca row.cb 
    row.d0 row.cap row.s0 row.ng row.nk row.listed row.peak row.squares 
    row.k row.price row.ceiling row.lm row.x1 row.x2 row.p1 row.p2 row.gam
    row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr row.fm row.fe row.nc 
    row.lv row.dl row.counts row.sizes 0#u64 0#u64

/-- [rime_earned::steer::bound]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.bound (row : params.Row) (r : Std.U64) : Result Std.U32 := do
  let p ← steer.moments row
  let l ← lift (core.convert.num.FromU64U32.from row.l)
  let i ← params.Row.scored row
  let all ← lift (UScalar.cast .U64 i)
  let (one, two) := p
  let i1 ← 256#u64 * r
  let i2 ← all - r
  let i3 ← i1 * i2
  let i4 ← two * l
  let i5 ← one * one
  let i6 ← i4 - i5
  let i7 ← i3 * i6
  let i8 ← all * l
  let i9 ← i8 * l
  let i10 ← i7 / i9
  let spread ← core.num.U64.isqrt i10
  let i11 ← lift (core.convert.num.FromU64U32.from row.s0)
  let i12 ← r * i11
  let i13 ← i12 / all
  let i14 ← 5#u64 * spread
  let i15 ← i14 / 2#u64
  let i16 ← i13 + i15
  let i17 ← lift (core.convert.num.FromU64U32.from row.cap)
  let i18 ← 3#u64 * i17
  let i19 ← i16 + i18
  ok (UScalar.cast .U32 i19)

/-- [rime_earned::steer::row_score]: loop body 1:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.row_score_loop0_loop0.body
  (x : Slice Std.U16) (turned : Slice Std.U16) (l : Std.U32) (half : Std.U16)
  (d0 : Std.U16) (cap : Std.U16) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (lanes : Array Std.U16 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some b =>
    let i ← 16#usize * a
    let i1 ← i + b
    let i2 ← Slice.index_usize x i1
    let i3 ← 16#usize * a
    let i4 ← i3 + b
    let i5 ← Slice.index_usize turned i4
    let i6 ← lift (core.num.U16.wrapping_add i2 i5)
    let i7 ← lift (UScalar.hcast .I16 i6)
    let size ← core.num.I16.unsigned_abs i7
    let i8 ← lift (core.num.U16.wrapping_add size half)
    let i9 ← lift (core.convert.num.FromU32U16.from i8)
    let i10 ← lift (core.num.U32.wrapping_mul i9 l)
    let i11 ← i10 >>> 16#i32
    let gain ← lift (UScalar.cast .U16 i11)
    let t ← lift (core.num.U16.saturating_sub gain d0)
    let i12 ← Array.index_usize lanes b
    let i13 ← lift (core.num.U16.wrapping_mul t t)
    let i14 ← lift (core.num.U16.wrapping_mul i13 t)
    let i15 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i14 cap
    let i16 ← lift (core.num.U16.wrapping_add i12 i15)
    let a1 ← Array.update lanes b i16
    ok (cont (iter1, a1))

/-- [rime_earned::steer::row_score]: loop 1:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.row_score_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U16)
  (turned : Slice Std.U16) (l : Std.U32) (half : Std.U16) (d0 : Std.U16)
  (cap : Std.U16) (lanes : Array Std.U16 16#usize) (a : Std.Usize) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, lanes1) => steer.row_score_loop0_loop0.body x turned l half d0
      cap a iter1 lanes1)
    (iter, lanes)

/-- [rime_earned::steer::row_score]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.row_score_loop0.body
  (x : Slice Std.U16) (turned : Slice Std.U16) (l : Std.U32) (half : Std.U16)
  (d0 : Std.U16) (cap : Std.U16) (iter : core.ops.range.Range Std.Usize)
  (lanes : Array Std.U16 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    16#usize)) (Array Std.U16 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some a =>
    let lanes1 ←
      steer.row_score_loop0_loop0 { start := 0#usize, «end» := 16#usize } x
        turned l half d0 cap lanes a
    ok (cont (iter1, lanes1))

/-- [rime_earned::steer::row_score]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.row_score_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U16)
  (turned : Slice Std.U16) (l : Std.U32) (half : Std.U16) (d0 : Std.U16)
  (cap : Std.U16) (lanes : Array Std.U16 16#usize) :
  Result (Array Std.U16 16#usize)
  := do
  loop
    (fun (iter1, lanes1) => steer.row_score_loop0.body x turned l half d0 cap
      iter1 lanes1)
    (iter, lanes)

/-- [rime_earned::steer::row_score]: loop body 2:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.row_score_loop1.body
  (lanes : Array Std.U16 16#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i ← Array.index_usize lanes b
    let i1 ← lift (core.convert.num.FromU32U16.from i)
    let sum1 ← lift (core.num.U32.wrapping_add sum i1)
    ok (cont (iter1, sum1))

/-- [rime_earned::steer::row_score]: loop 2:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.row_score_loop1
  (iter : core.ops.range.Range Std.Usize) (lanes : Array Std.U16 16#usize)
  (sum : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, sum1) => steer.row_score_loop1.body lanes iter1 sum1)
    (iter, sum)

/-- [rime_earned::steer::row_score]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.row_score
  (row : params.Row) (x : Slice Std.U16) (turned : Slice Std.U16) :
  Result Std.U32
  := do
  let x1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) x { «end» := 256#usize }
  let turned1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U16) turned { «end» := 256#usize }
  let l ← lift (row.l &&& 255#u32)
  let i ← 32768#u32 / row.l
  let half ← lift (UScalar.cast .U16 i)
  let d0 ← lift (UScalar.cast .U16 row.d0)
  let cap ← lift (UScalar.cast .U16 row.cap)
  let lanes := Array.repeat 16#usize 0#u16
  let lanes1 ←
    steer.row_score_loop0 { start := 0#usize, «end» := 16#usize } x1 turned1 l
      half d0 cap lanes
  steer.row_score_loop1 { start := 0#usize, «end» := 16#usize } lanes1 0#u32

/-- [rime_earned::steer::{rime_earned::steer::Steering}::new]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.new_loop.body
  (r : params.Row) (image : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (bounds : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, bounds))
  | some s =>
    let i ← s + 1#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) image i
    let v ← steer.phases a
    let first1 ← alloc.vec.Vec.push first v
    let i1 ← lift (UScalar.cast .U64 s)
    let i2 ← i1 + 1#u64
    let i3 ← steer.bound r i2
    let bounds1 ← alloc.vec.Vec.push bounds i3
    ok (cont (iter1, first1, bounds1))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::new]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.new_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (image : alloc.vec.Vec (Array Std.U32 256#usize))
  (first : alloc.vec.Vec (alloc.vec.Vec Std.U16))
  (bounds : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U16)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, first1, bounds1) => steer.Steering.new_loop.body r image iter1
      first1 bounds1)
    (iter, first, bounds)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::new]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.Steering.new
  (g : group.Group) (file1 : file.File) : Result steer.Steering := do
  let image ← file.first_column g file1.v0
  let i ← params.Row.scored g.row
  let (first, bounds) ←
    steer.Steering.new_loop { start := 0#usize, «end» := i } g.row image
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U16)) (alloc.vec.Vec.new Std.U32)
  ok { image, first, bounds }

/-- [rime_earned::steer::{rime_earned::steer::Steering}::passes]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.passes_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (v1 : alloc.vec.Vec Std.U32)
  (row : params.Row) (x : Slice Std.U16) (e : Std.Usize) (scored : Std.Usize)
  (sum : Std.U32) (s : Std.Usize) :
  Result (ControlFlow (Std.U32 × Std.Usize) (Std.U32 × Std.Usize))
  := do
  if s < scored
  then
    if s = 0#usize
    then
      let i ← 256#usize * s
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16) x
          { start := i }
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U16)) v s
      let i1 ← 512#usize - e
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U16) v2 { start := i1 }
      let i2 ← steer.row_score row s1 s2
      let sum1 ← sum + i2
      let s3 ← s + 1#usize
      ok (cont (sum1, s3))
    else
      let i ← s - 1#usize
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
          i
      if sum <= i1
      then
        let i2 ← 256#usize * s
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16) x
            { start := i2 }
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U16)) v s
        let i3 ← 512#usize - e
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U16) v2 { start := i3 }
        let i4 ← steer.row_score row s1 s2
        let sum1 ← sum + i4
        let s3 ← s + 1#usize
        ok (cont (sum1, s3))
      else ok (done (sum, s))
  else ok (done (sum, s))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::passes]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.passes_loop
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U16)) (v1 : alloc.vec.Vec Std.U32)
  (row : params.Row) (x : Slice Std.U16) (e : Std.Usize) (sum : Std.U32)
  (s : Std.Usize) (scored : Std.Usize) :
  Result (Std.U32 × Std.Usize)
  := do
  loop
    (fun (sum1, s1) => steer.Steering.passes_loop.body v v1 row x e scored sum1
      s1)
    (sum, s)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::passes]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.Steering.passes
  (self : steer.Steering) (row : params.Row) (x : Slice Std.U16)
  (e : Std.Usize) :
  Result Bool
  := do
  let scored := alloc.vec.Vec.len self.bounds
  let (sum, s) ←
    steer.Steering.passes_loop self.first self.bounds row x e 0#u32 0#usize
      scored
  if s = scored
  then
    let i ← scored - 1#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.bounds i
    ok (sum <= i1)
  else ok false

/-- [rime_earned::steer::{rime_earned::steer::Steering}::screen]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.screen_loop0.body
  (start : Slice Std.U16) (o : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done x)
  | some p =>
    let i ← Slice.index_usize start p
    let i1 ← 256#usize + p
    let i2 ← Slice.index_usize o i1
    let i3 ← steer.phase i2
    let i4 ← lift (core.num.U16.wrapping_add i i3)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) x
        p
    let x1 := index_mut_back i4
    ok (cont (iter1, x1))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::screen]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.screen_loop0
  (iter : core.ops.range.Range Std.Usize) (start : Slice Std.U16)
  (o : Slice Std.U32) (x : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, x1) => steer.Steering.screen_loop0.body start o iter1 x1)
    (iter, x)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::screen]: loop body 1:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.screen_loop1.body
  (self : steer.Steering) (row : params.Row) (x : alloc.vec.Vec Std.U16)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some e =>
    let s := alloc.vec.Vec.deref x
    let b ← steer.Steering.passes self row s e
    if b
    then let out1 ← alloc.vec.Vec.push out e
         ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::screen]: loop 1:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.screen_loop1
  (iter : core.ops.range.Range Std.Usize) (self : steer.Steering)
  (row : params.Row) (x : alloc.vec.Vec Std.U16)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => steer.Steering.screen_loop1.body self row x iter1
      out1)
    (iter, out)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::screen]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.Steering.screen
  (self : steer.Steering) (row : params.Row) (start : Slice Std.U16)
  (o : Slice Std.U32) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len start
  let x ← alloc.vec.from_elem core.clone.CloneU16 0#u16 i
  let i1 := Slice.len start
  let x1 ←
    steer.Steering.screen_loop0 { start := 0#usize, «end» := i1 } start o x
  steer.Steering.screen_loop1 { start := 0#usize, «end» := 512#usize } self row
    x1 (alloc.vec.Vec.new Std.Usize)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::exact]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.exact_loop.body
  (self : steer.Steering) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) sum p
    let i1 ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) self.image i1
    let i2 ← p % 256#usize
    let i3 ← file.turned a e i2
    let i4 ← mldsa.ring.add i i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        sum p
    let sum1 := index_mut_back i4
    ok (cont (iter1, sum1))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::exact]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.exact_loop
  (iter : core.ops.range.Range Std.Usize) (self : steer.Steering)
  (e : Std.Usize) (sum : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, sum1) => steer.Steering.exact_loop.body self e iter1 sum1)
    (iter, sum)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::exact]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.Steering.exact
  (self : steer.Steering) (row : params.Row) (base : Slice Std.U16)
  (o : Slice Std.U32) (e : Std.Usize) :
  Result Std.U32
  := do
  let sum ← alloc.slice.Slice.to_vec core.clone.CloneU32 o
  let i := alloc.vec.Vec.len sum
  let sum1 ←
    steer.Steering.exact_loop { start := 256#usize, «end» := i } self e sum
  let s := alloc.vec.Vec.deref sum1
  let v ← view.gains row base s
  let s1 := alloc.vec.Vec.deref v
  view.score row s1

/-- [rime_earned::steer::{rime_earned::steer::Steering}::better]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.better_loop.body
  (self : steer.Steering) (r : params.Row) (base : Slice Std.U16)
  (b : Std.Usize) (o : alloc.vec.Vec Std.U32) (left : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : steer.Best) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Best)
    steer.Best)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some a =>
    let s := alloc.vec.Vec.deref o
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        left a
    let score ← steer.Steering.exact self r base s i
    if score < out.score
    then
      let i1 ← 512#usize * b
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          left a
      let i3 ← i1 + i2
      let i4 ← lift (UScalar.cast .U16 i3)
      ok (cont (iter1, { index := i4, score }))
    else ok (cont (iter1, out))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::better]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.better_loop
  (iter : core.ops.range.Range Std.Usize) (self : steer.Steering)
  (r : params.Row) (base : Slice Std.U16) (b : Std.Usize)
  (o : alloc.vec.Vec Std.U32) (left : alloc.vec.Vec Std.Usize)
  (out : steer.Best) :
  Result steer.Best
  := do
  loop
    (fun (iter1, out1) => steer.Steering.better_loop.body self r base b o left
      iter1 out1)
    (iter, out)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::better]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.Steering.better
  (self : steer.Steering) (g : group.Group) (file1 : file.File)
  (base : Slice Std.U16) (start : Slice Std.U16) (b : Std.Usize)
  (best : steer.Best) :
  Result steer.Best
  := do
  let a ← file.File.centre_for file1 g b base
  let o ← file.File.image file1 g a b
  let s := alloc.vec.Vec.deref o
  let left ← steer.Steering.screen self g.row start s
  let i := alloc.vec.Vec.len left
  steer.Steering.better_loop { start := 0#usize, «end» := i } self g.row base b
    o left best

/-- [rime_earned::steer::{rime_earned::steer::Steering}::steer]: loop body 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.steer_loop0.body
  (base : Slice Std.U16) (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (start : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done start)
  | some p =>
    let i1 ← Slice.index_usize base p
    let i2 ← lift (core.convert.num.FromU32U16.from i1)
    let i3 ← i2 % i
    let i4 ← i3 * 65536#u32
    let i5 ← i / 2#u32
    let i6 ← i4 + i5
    let i7 ← i6 / i
    let i8 ← lift (UScalar.cast .U16 i7)
    let start1 ← alloc.vec.Vec.push start i8
    ok (cont (iter1, start1))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::steer]: loop 0:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.steer_loop0
  (iter : core.ops.range.Range Std.Usize) (base : Slice Std.U16) (i : Std.U32)
  (start : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, start1) => steer.Steering.steer_loop0.body base i iter1
      start1)
    (iter, start)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::steer]: loop body 1:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop_body]
def _root_.rime_earned.steer.Steering.steer_loop1.body
  (self : steer.Steering) (i : Std.U8) (k : params.Kind) (s : mldsa.params.Set)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.U64)
  (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64) (i8 : Std.U32) (i9 : Std.U32)
  (i10 : Std.U32) (i11 : Std.U32) (i12 : Std.Usize) (i13 : Std.Usize)
  (i14 : Std.Usize) (i15 : Std.Usize) (i16 : Std.U64) (i17 : Std.U64)
  (i18 : Std.U64) (i19 : Std.U32) (i20 : Std.U32) (i21 : Std.U32)
  (i22 : Std.Usize) (i23 : Std.Usize) (i24 : Std.Usize) (i25 : Std.U32)
  (i26 : Std.U32) (i27 : Std.Usize) (i28 : Std.U64) (i29 : Std.U64)
  (i30 : Std.U64) (i31 : Std.U64) (i32 : Std.U64) (i33 : Std.U64)
  (i34 : Std.U64) (i35 : Std.U64) (i36 : Std.U32) (i37 : Std.U32)
  (i38 : Std.U64) (i39 : Std.U64) (i40 : Std.U64) (i41 : Std.U64)
  (i42 : Std.U64) (i43 : Std.U32) (i44 : Std.U64) (i45 : Std.U64)
  (i46 : Std.U64) (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec params.Size)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (file1 : file.File) (base : Slice Std.U16)
  (start : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (best : steer.Best) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Best)
    steer.Best)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done best)
  | some b =>
    let s1 := alloc.vec.Vec.deref start
    let best1 ←
      steer.Steering.better self
        {
          row :=
            {
              number := i,
              kind := k,
              set := s,
              t := i1,
              n := i2,
              h := i3,
              b1 := i4,
              bw := i5,
              ba := i6,
              bb := i7,
              l0 := i8,
              l := i9,
              ratio := i10,
              fine := i11,
              m := i12,
              hw := i13,
              ha := i14,
              hb := i15,
              cw := i16,
              ca := i17,
              cb := i18,
              d0 := i19,
              cap := i20,
              s0 := i21,
              ng := i22,
              nk := i23,
              listed := i24,
              peak := i25,
              squares := i26,
              k := i27,
              price := i28,
              ceiling := i29,
              lm := i30,
              x1 := i31,
              x2 := i32,
              p1 := i33,
              p2 := i34,
              gam := i35,
              nb1 := i36,
              nb2 := i37,
              chi := i38,
              a1 := i39,
              a2 := i40,
              nr := i41,
              fm := i42,
              fe := i43,
              nc := i44,
              lv := i45,
              dl := i46,
              counts := v,
              sizes := v1
            },
          did := a,
          gid := a1,
          a := m,
          a1 := v2,
          pk := v3,
          tr := a2,
          low := v4,
          images := v5,
          «public» := pk,
          wide := g,
          coarse := g1,
          fine := g2,
          first := p,
          tables := t,
          admit := a3,
          moves := v6,
          «seal» := i47
        } file1 base s1 b best
    ok (cont (iter1, best1))

/-- [rime_earned::steer::{rime_earned::steer::Steering}::steer]: loop 1:
    Source: 'rime-earned/src/steer.rs' -/
@[rust_loop]
def _root_.rime_earned.steer.Steering.steer_loop1
  (iter : core.ops.range.Range Std.Usize) (self : steer.Steering) (i : Std.U8)
  (k : params.Kind) (s : mldsa.params.Set) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.U64) (i5 : Std.U64) (i6 : Std.U64) (i7 : Std.U64)
  (i8 : Std.U32) (i9 : Std.U32) (i10 : Std.U32) (i11 : Std.U32)
  (i12 : Std.Usize) (i13 : Std.Usize) (i14 : Std.Usize) (i15 : Std.Usize)
  (i16 : Std.U64) (i17 : Std.U64) (i18 : Std.U64) (i19 : Std.U32)
  (i20 : Std.U32) (i21 : Std.U32) (i22 : Std.Usize) (i23 : Std.Usize)
  (i24 : Std.Usize) (i25 : Std.U32) (i26 : Std.U32) (i27 : Std.Usize)
  (i28 : Std.U64) (i29 : Std.U64) (i30 : Std.U64) (i31 : Std.U64)
  (i32 : Std.U64) (i33 : Std.U64) (i34 : Std.U64) (i35 : Std.U64)
  (i36 : Std.U32) (i37 : Std.U32) (i38 : Std.U64) (i39 : Std.U64)
  (i40 : Std.U64) (i41 : Std.U64) (i42 : Std.U64) (i43 : Std.U32)
  (i44 : Std.U64) (i45 : Std.U64) (i46 : Std.U64) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec params.Size) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize)) (v3 : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (Array Std.I32 256#usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (pk : mldsa.verify.PublicKey) (g : capped.round.Grid)
  (g1 : capped.round.Grid) (g2 : capped.round.Grid) (p : gauss.Planes)
  (t : capped.spectrum.Tables) (a3 : admit.Admit) (v6 : alloc.vec.Vec Std.U16)
  (i47 : Std.U64) (file1 : file.File) (base : Slice Std.U16)
  (start : alloc.vec.Vec Std.U16) (best : steer.Best) :
  Result steer.Best
  := do
  loop
    (fun (iter1, best1) => steer.Steering.steer_loop1.body self i k s i1 i2 i3
      i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20 i21 i22 i23
      i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38 i39 i40 i41
      i42 i43 i44 i45 i46 v v1 a a1 m v2 v3 a2 v4 v5 pk g g1 g2 p t a3 v6 i47
      file1 base start iter1 best1)
    (iter, best)

/-- [rime_earned::steer::{rime_earned::steer::Steering}::steer]:
    Source: 'rime-earned/src/steer.rs' -/
def _root_.rime_earned.steer.Steering.steer
  (self : steer.Steering) (g : group.Group) (file1 : file.File)
  (base : Slice Std.U16) :
  Result (Option Std.U16)
  := do
  let i ← params.Row.places g.row
  let start := alloc.vec.Vec.with_capacity Std.U16 i
  let i1 ← g.row.s0 + 1#u32
  let i2 ← params.Row.places g.row
  let start1 ←
    steer.Steering.steer_loop0 { start := 256#usize, «end» := i2 } base 
      g.row.l start
  let best ←
    steer.Steering.steer_loop1 { start := 0#usize, «end» := 128#usize } self
      g.row.number g.row.kind g.row.set g.row.t g.row.n g.row.h g.row.b1
      g.row.bw g.row.ba g.row.bb g.row.l0 g.row.l g.row.ratio g.row.fine
      g.row.m g.row.hw g.row.ha g.row.hb g.row.cw g.row.ca g.row.cb g.row.d0
      g.row.cap g.row.s0 g.row.ng g.row.nk g.row.listed g.row.peak
      g.row.squares g.row.k g.row.price g.row.ceiling g.row.lm g.row.x1
      g.row.x2 g.row.p1 g.row.p2 g.row.gam g.row.nb1 g.row.nb2 g.row.chi
      g.row.a1 g.row.a2 g.row.nr g.row.fm g.row.fe g.row.nc g.row.lv 
      g.row.dl g.row.counts g.row.sizes g.did g.gid g.a g.a1 g.pk g.tr 
      g.low g.images g.public g.wide g.coarse g.fine g.first g.tables 
      g.admit g.moves g.seal file1 base start1 { index := 0#u16, score := i1 }
  if best.score <= g.row.s0
  then ok (some best.index)
  else ok none

end rime_earned
