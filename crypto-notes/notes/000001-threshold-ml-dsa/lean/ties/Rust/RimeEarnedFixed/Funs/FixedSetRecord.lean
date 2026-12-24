-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedFixed.Types
import Rust.RimeEarnedFixed.Funs.FixedSetDescribe
import Rust.RimeEarnedFixed.Funs.FixedSetTranscript
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::record::box_len]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.box_len (t : Std.Usize) : Result Std.Usize := do
  let i ← t + 1#usize
  let i1 ← 32#usize * i
  let i2 ← i1 + 1#usize
  i2 + 64#usize

/-- [rime_earned::fixed_set::record::{rime_earned::fixed_set::record::Made}::key_id]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.Made.key_id
  (self : fixed_set.record.Made) (i : Std.U16) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU16 i j
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i3 ← i1 - i2
  let i4 ← lift (core.convert.num.FromUsizeU16.from i3)
  let «at» ← 64#usize * i4
  let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i j
  let i6 ← lift (core.convert.num.FromUsizeU16.from i5)
  let i7 ← i6 - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.ids i7
  let i8 ← «at» + 64#usize
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
    { start := «at», «end» := i8 }

/-- [rime_earned::fixed_set::record::public_key]: loop body 1:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.record.public_key_loop0_loop0.body
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize))) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some l =>
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) t l
    let v ← Slice.index_usize images a
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v l
    let a3 ← mldsa.ring.add_assign a1 a2
    let t1 := index_mut_back a3
    ok (cont (iter1, t1))

/-- [rime_earned::fixed_set::record::public_key]: loop 1:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.record.public_key_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) (a : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => fixed_set.record.public_key_loop0_loop0.body images a
      iter1 t1)
    (iter, t)

/-- [rime_earned::fixed_set::record::public_key]: loop body 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.record.public_key_loop0.body
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some a =>
    let i := alloc.vec.Vec.len t
    let t1 ←
      fixed_set.record.public_key_loop0_loop0 { start := 0#usize, «end» := i }
        images t a
    ok (cont (iter1, t1))

/-- [rime_earned::fixed_set::record::public_key]: loop 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.record.public_key_loop0
  (iter : core.ops.range.Range Std.Usize)
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize)))
  (t : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => fixed_set.record.public_key_loop0.body images iter1 t1)
    (iter, t)

/-- [rime_earned::fixed_set::record::public_key]: loop body 2:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.record.public_key_loop1.body
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (low : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) t l
    let a1 ← mldsa.ring.centred a
    let low1 ← alloc.vec.Vec.push low a1
    ok (cont (iter1, low1))

/-- [rime_earned::fixed_set::record::public_key]: loop 2:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.record.public_key_loop1
  (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec (Array Std.U32 256#usize))
  (low : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, low1) => fixed_set.record.public_key_loop1.body t iter1 low1)
    (iter, low)

/-- [rime_earned::fixed_set::record::public_key]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.public_key
  (row : params.Row) (rho : Array Std.U8 32#usize)
  (images : Slice (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i ← params.Row.k2 row
  let t ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 ← mldsa.params.Set.pk_len row.set
  let pk ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 := Slice.len images
  let t1 ←
    fixed_set.record.public_key_loop0 { start := 0#usize, «end» := i2 } images
      t
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t1)
  let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut pk)
  let (s2, s3) ← mldsa.sign.split_public row.set rho s s1
  let t2 := deref_mut_back s2
  let i3 := alloc.vec.Vec.len t2
  let low := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) i3
  let i4 := alloc.vec.Vec.len t2
  let pk1 := deref_mut_back1 s3
  let low1 ←
    fixed_set.record.public_key_loop1 { start := 0#usize, «end» := i4 } t2 low
  ok (pk1, low1)

/-- [rime_earned::fixed_set::record::read_images]: loop body 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.record.read_images_loop.body
  («public» : Slice Std.U8) (i : Std.U8) (k : params.Kind)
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
  (v1 : alloc.vec.Vec params.Size) (iter : core.ops.range.Range Std.Usize)
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool) ((alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (images, fine))
  | some a =>
    let i47 := Slice.len «public»
    let i48 ←
      fixed_set.piece.image_len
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
        }
    let i49 ← a + 1#usize
    let i50 ← i48 * i49
    let i51 ← i47 - i50
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) «public»
        { start := i51 }
    let i52 ←
      params.Row.k2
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
        }
    let image ← fixed_set.transcript.unpacked s1 i52
    let s2 := alloc.vec.Vec.deref image
    let i53 ←
      params.Row.k2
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
        }
    let b ← mldsa.verify.reduced s2 i53
    let images1 ← alloc.vec.Vec.push images image
    ok (cont (iter1, images1, fine && b))

/-- [rime_earned::fixed_set::record::read_images]: loop 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.record.read_images_loop
  (iter : core.ops.range.Range Std.Usize) («public» : Slice Std.U8)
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
  (images : alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize)))
  (fine : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool)
  := do
  loop
    (fun (iter1, images1, fine1) => fixed_set.record.read_images_loop.body
      «public» i k s i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17
      i18 i19 i20 i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35
      i36 i37 i38 i39 i40 i41 i42 i43 i44 i45 i46 v v1 iter1 images1 fine1)
    (iter, images, fine)

/-- [rime_earned::fixed_set::record::read_images]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.record.read_images
  («public» : Slice Std.U8) (row : params.Row) :
  Result ((alloc.vec.Vec (alloc.vec.Vec (Array Std.U32 256#usize))) × Bool)
  := do
  fixed_set.record.read_images_loop { start := 0#usize, «end» := row.t }
    «public» row.number row.kind row.set row.t row.n row.h row.b1 row.bw 
    row.ba row.bb row.l0 row.l row.ratio row.fine row.m row.hw row.ha 
    row.hb row.cw row.ca row.cb row.d0 row.cap row.s0 row.ng row.nk row.listed
    row.peak row.squares row.k row.price row.ceiling row.lm row.x1 row.x2
    row.p1 row.p2 row.gam row.nb1 row.nb2 row.chi row.a1 row.a2 row.nr 
    row.fm row.fe row.nc row.lv row.dl row.counts row.sizes (alloc.vec.Vec.new
    (alloc.vec.Vec (Array Std.U32 256#usize))) true

/-- [rime_earned::fixed_set::record::read_ids]: loop body 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.record.read_ids_loop.body
  («public» : Slice Std.U8) (t : Std.U16) (iter : core.ops.range.Range Std.U16)
  (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Std.Usize) (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done ids)
  | some j =>
    let i ← fixed_set.transcript.ids_len t j
    let «end» ← «at» + i
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) «public» { start := «at», «end» }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let ids1 ← alloc.vec.Vec.push ids v
    ok (cont (iter1, ids1, «end»))

/-- [rime_earned::fixed_set::record::read_ids]: loop 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.record.read_ids_loop
  (iter : core.ops.range.Range Std.U16) («public» : Slice Std.U8) (t : Std.U16)
  (ids : alloc.vec.Vec (alloc.vec.Vec Std.U8)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, ids1, at1) => fixed_set.record.read_ids_loop.body «public» t
      iter1 ids1 at1)
    (iter, ids, «at»)

/-- [rime_earned::fixed_set::record::read_ids]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.read_ids
  («public» : Slice Std.U8) (t : Std.U16) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i ← t + 1#u16
  fixed_set.record.read_ids_loop { start := 1#u16, «end» := i } «public» t
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) 96#usize

/-- [rime_earned::fixed_set::record::key_name]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.key_name
  (pid : Array Std.U8 64#usize) (view1 : Array Std.U8 64#usize)
  («public» : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 103#u8, 114#u8, 111#u8, 117#u8, 112#u8 ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice pid)
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice view1)
  let f2 ← frame.Framed.part f1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 117#u8, 98#u8, 108#u8, 105#u8, 99#u8 ]))
  let f3 ← frame.hk s3
  let f4 ← frame.Framed.part f3 «public»
  let a ← frame.Framed.public 64#usize f4
  let s4 ← lift (Array.to_slice a)
  let f5 ← frame.Framed.part f2 s4
  frame.Framed.public 64#usize f5

/-- [rime_earned::fixed_set::record::{rime_earned::fixed_set::record::Made}::new]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.Made.new
  (d : fixed_set.describe.Description) (view1 : Array Std.U8 64#usize)
  («public» : Slice Std.U8) :
  Result (core.result.Result fixed_set.record.Made Abort)
  := do
  let rho := Array.repeat 32#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «public» { «end» := 32#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let (images, fine) ← fixed_set.record.read_images «public» d.row
  if fine
  then
    let rho1 := to_slice_mut_back s2
    let s3 := alloc.vec.Vec.deref images
    let (pk, low) ← fixed_set.record.public_key d.row rho1 s3
    let a ← fixed_set.record.key_name d.pid view1 «public»
    let s4 := alloc.vec.Vec.deref pk
    let r ← group.Group.new d.row d.pid a s4 low images
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a1 ← pack.digest_at «public» 32#usize
      let i ← fixed_set.describe.Description.t d
      let v ← fixed_set.record.read_ids «public» i
      ok (core.result.Result.Ok { g := val, sid := a1, ids := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        fixed_set.record.Made (core.convert.FromSame Abort) residual
  else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::fixed_set::record::certified]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.certified
  (gid : Array Std.U8 64#usize) (i : Std.U16) (boxed : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
        ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 i
  let f3 ← frame.Framed.part f2 boxed
  frame.Framed.public 64#usize f3

/-- [rime_earned::fixed_set::record::all_ids_len]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.all_ids_len (t : Std.Usize) : Result Std.Usize := do
  let i ← 32#usize * t
  let i1 ← t + 1#usize
  i * i1

/-- [rime_earned::fixed_set::record::public_len]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.public_len (row : params.Row) : Result Std.Usize := do
  let i ← fixed_set.record.all_ids_len row.t
  let i1 ← 96#usize + i
  let i2 ← fixed_set.piece.image_len row
  let i3 ← i2 * row.t
  i1 + i3

/-- [rime_earned::fixed_set::record::read_boxes]: loop body 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.record.read_boxes_loop.body
  (v : alloc.vec.Vec Std.U8) (i : Std.U8) (k : params.Kind)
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
  (i45 : Std.U64) (i46 : Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec params.Size) (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (a : Array Std.U8 64#usize) (gid : Array Std.U8 64#usize) (b : Slice Std.U8)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (boxes, fine))
  | some a1 =>
    let i47 ← lift (UScalar.cast .U16 a1)
    let j ← i47 + 1#u16
    let i48 ← len + capped.ext.SIGNATURE
    let «at» ← a1 * i48
    let i49 ← «at» + len
    let boxed ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» := i49 }
    let i50 ← «at» + len
    let i51 ← «at» + len
    let i52 ← i51 + capped.ext.SIGNATURE
    let sig ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i50, «end» := i52 }
    let fine1 : Bool ←
      if fine
      then
        do
        let s1 ←
          fixed_set.describe.Description.key
            {
              bytes := v,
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
                  counts := v1,
                  sizes := v2
                },
              keys := v3,
              pid := a
            } j
        let s2 ←
          lift (Array.to_slice
            (Array.make 7#usize [
              99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 121#u8
              ]))
        let a2 ← fixed_set.record.certified gid j boxed
        let s3 ← lift (Array.to_slice a2)
        fixed_set.describe.identity_verify s1 s2 s3 sig
      else ok false
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 boxed
    let boxes1 ← alloc.vec.Vec.push boxes v4
    ok (cont (iter1, boxes1, fine1))

/-- [rime_earned::fixed_set::record::read_boxes]: loop 0:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.record.read_boxes_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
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
  (v1 : alloc.vec.Vec Std.U64) (v2 : alloc.vec.Vec params.Size)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Array Std.U8 64#usize)
  (gid : Array Std.U8 64#usize) (b : Slice Std.U8) (len : Std.Usize)
  (boxes : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (fine : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, boxes1, fine1) => fixed_set.record.read_boxes_loop.body v i k
      s i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19 i20
      i21 i22 i23 i24 i25 i26 i27 i28 i29 i30 i31 i32 i33 i34 i35 i36 i37 i38
      i39 i40 i41 i42 i43 i44 i45 i46 v1 v2 v3 a gid b len iter1 boxes1 fine1)
    (iter, boxes, fine)

/-- [rime_earned::fixed_set::record::read_boxes]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.read_boxes
  (d : fixed_set.describe.Description) (gid : Array Std.U8 64#usize)
  (b : Slice Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  let len ← fixed_set.record.box_len d.row.t
  fixed_set.record.read_boxes_loop { start := 0#usize, «end» := d.row.t }
    d.bytes d.row.number d.row.kind d.row.set d.row.t d.row.n d.row.h 
    d.row.b1 d.row.bw d.row.ba d.row.bb d.row.l0 d.row.l d.row.ratio 
    d.row.fine d.row.m d.row.hw d.row.ha d.row.hb d.row.cw d.row.ca d.row.cb
    d.row.d0 d.row.cap d.row.s0 d.row.ng d.row.nk d.row.listed d.row.peak
    d.row.squares d.row.k d.row.price d.row.ceiling d.row.lm d.row.x1 
    d.row.x2 d.row.p1 d.row.p2 d.row.gam d.row.nb1 d.row.nb2 d.row.chi 
    d.row.a1 d.row.a2 d.row.nr d.row.fm d.row.fe d.row.nc d.row.lv d.row.dl
    d.row.counts d.row.sizes d.keys d.pid gid b len (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8)) true

/-- [rime_earned::fixed_set::record::check]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.check
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result fixed_set.record.Checked Abort)
  := do
  let r ← fixed_set.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len description
    let i1 ← lift (UScalar.cast .U32 i)
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let head ← pack.join s description
    let i2 := Slice.len data
    let i3 := alloc.vec.Vec.len head
    if i2 < i3
    then ok (core.result.Result.Err Abort.Refused)
    else
      let i4 := alloc.vec.Vec.len head
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) data
          { «end» := i4 }
      let s2 := alloc.vec.Vec.deref head
      let b ← capped.wipe.same s1 s2
      if b
      then
        let i5 := alloc.vec.Vec.len head
        let «at» ← i5 + 64#usize
        let i6 ← fixed_set.record.public_len val.row
        let «end» ← «at» + i6
        let i7 := Slice.len data
        let i8 ← fixed_set.record.box_len val.row.t
        let i9 ← i8 + capped.ext.SIGNATURE
        let i10 ← val.row.t * i9
        let i11 ← «end» + i10
        if i7 != i11
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i12 ← «at» - 64#usize
          let a1 ← pack.digest_at data i12
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
              { start := «at», «end» }
          let r1 ← fixed_set.record.Made.new val a1 s3
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data
                { start := «end» }
            let (boxes, fine) ← fixed_set.record.read_boxes val val1.g.gid s4
            if fine
            then
              ok (core.result.Result.Ok
                { made := val1, description := val, boxes })
            else ok (core.result.Result.Err Abort.Nobody)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              fixed_set.record.Checked (core.convert.FromSame Abort) residual
      else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      fixed_set.record.Checked (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::record::group]:
    Source: 'rime-earned/src/fixed_set/record.rs' -/
def _root_.rime_earned.fixed_set.record.group
  (description : Slice Std.U8) (data : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← fixed_set.record.check description data
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val.made.g)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

end rime_earned
