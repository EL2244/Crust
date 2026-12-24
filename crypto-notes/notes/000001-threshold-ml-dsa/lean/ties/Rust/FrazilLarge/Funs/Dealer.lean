-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.CoreSrcArrayEquality
import Rust.FrazilLarge.Funs.Key
import Rust.FrazilLarge.Funs.Lib
import Rust.FrazilLarge.Funs.Profile
import Rust.FrazilLarge.Funs.ZeroizeSrcLib
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::dealer::STACK]
    Source: 'frazil-large/src/dealer.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.dealer.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [frazil_large::dealer::small]: loop body 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.small_loop.body
  (s : mldsa.keccak.Stream) (b : Array Std.U8 1#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U8 1#usize))
    (mldsa.keccak.Stream × (Array Std.U8 1#usize)))
  := do
  let i ← Array.index_usize b 0#usize
  let i1 ← lift (i &&& 15#u8)
  let b1 ← ct.open core.core.marker.CopyBool (i1 < 9#u8)
  if b1
  then ok (done (s, b))
  else
    let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut b)
    let (s2, s3) ← mldsa.keccak.Stream.squeeze s s1
    let b2 := to_slice_mut_back s3
    ok (cont (s2, b2))

/-- [frazil_large::dealer::small]: loop 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.small_loop
  (s : mldsa.keccak.Stream) (b : Array Std.U8 1#usize) :
  Result (mldsa.keccak.Stream × (Array Std.U8 1#usize))
  := do
  loop
    (fun (s1, b1) => dealer.small_loop.body s1 b1)
    (s, b)

/-- [frazil_large::dealer::small]:
    Source: 'frazil-large/src/dealer.rs' -/
def _root_.frazil_large.dealer.small
  (s : mldsa.keccak.Stream) : Result (Std.I64 × mldsa.keccak.Stream) := do
  let (s1, b) ← dealer.small_loop s (Array.make 1#usize [ 15#u8 ])
  let i ← Array.index_usize b 0#usize
  let i1 ← lift (i &&& 15#u8)
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← lift (core.num.I64.wrapping_sub 4#i64 i2)
  ok (i3, s1)

/-- [frazil_large::dealer::ending]:
    Source: 'frazil-large/src/dealer.rs' -/
def _root_.frazil_large.dealer.ending
  (b : Slice Std.U8) : Result (zeroize.Zeroizing (Array Std.U8 64#usize)) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ b ]))
  let a ← seed_engine.hash.digest (Rust.toStr "frazil-large/string") s
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [frazil_large::dealer::single]: loop body 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.single_loop0.body
  (key1 : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (lanes : large_engine.base.Planes large_engine.base.Small Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Small Std.U32))
    (large_engine.base.Planes large_engine.base.Small Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some k =>
    let c ← k / profile.BOTH
    let i ← k % profile.BOTH
    let (s, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 lanes c
    let i1 ← i / 4#usize
    let i2 ← i % 4#usize
    let a ← Array.index_usize large_engine.points.IN i2
    let i3 ← Array.index_usize a c
    let i4 ← Slice.index_usize key1 i
    let i5 ← lift (IScalar.hcast .U64 i4)
    let i6 ← large_engine.base.Small.Insts.Large_engineBaseBaseU32.mul i3 i5
    let s1 ← large_engine.base.Small.Insts.Large_engineBaseBaseU32.put s i1 i6
    let lanes1 := plane_mut_back s1
    ok (cont (iter1, lanes1))

/-- [frazil_large::dealer::single]: loop 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.single_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice Std.I64)
  (lanes : large_engine.base.Planes large_engine.base.Small Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Small Std.U32)
  := do
  loop
    (fun (iter1, lanes1) => dealer.single_loop0.body key1 iter1 lanes1)
    (iter, lanes)

/-- [frazil_large::dealer::single]: loop body 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.single_loop1.body
  (key1 : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (long : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done long)
  | some i =>
    let i1 ← Slice.index_usize key1 i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← mldsa.ring.from_signed i2
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        long.data i
    let v := index_mut_back i3
    ok (cont (iter1, { long with data := v }))

/-- [frazil_large::dealer::single]: loop 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.single_loop1
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice Std.I64)
  (long : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, long1) => dealer.single_loop1.body key1 iter1 long1)
    (iter, long)

/-- [frazil_large::dealer::single]:
    Source: 'frazil-large/src/dealer.rs' -/
def _root_.frazil_large.dealer.single
  (key1 : Slice Std.I64) :
  Result ((large_engine.base.Planes large_engine.base.Small Std.U32) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let i ← profile.BOTH / 4#usize
  let lanes ←
    large_engine.base.Planes.new
      large_engine.base.Small.Insts.Large_engineBaseBaseU32 8#usize i
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let long ←
    large_engine.base.Planes.new
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 1#usize i1
  let i2 ← 8#usize * profile.BOTH
  let lanes1 ← dealer.single_loop0 { start := 0#usize, «end» := i2 } key1 lanes
  let i3 ← Array.index_usize profile.PLACES 0#usize
  let long1 ← dealer.single_loop1 { start := 0#usize, «end» := i3 } key1 long
  ok (lanes1, long1)

/-- [frazil_large::dealer::loaded]: loop body 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.loaded_loop0.body
  (key1 : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (equal : large_engine.base.Planes large_engine.base.Small Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Small Std.U32))
    (large_engine.base.Planes large_engine.base.Small Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done equal)
  | some i =>
    let i1 ← i % profile.BOTH
    let i2 ← Slice.index_usize key1 i1
    let i3 ← i / profile.BOTH
    let i4 ← 8#usize * i3
    let (s, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 equal i4
    let i5 ← i % profile.BOTH
    let i6 ← lift (IScalar.hcast .U32 i2)
    let s1 ← Slice.update s i5 i6
    let p := plane_mut_back s1
    ok (cont (iter1, p))

/-- [frazil_large::dealer::loaded]: loop 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.loaded_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice Std.I64)
  (equal : large_engine.base.Planes large_engine.base.Small Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Small Std.U32)
  := do
  loop
    (fun (iter1, equal1) => dealer.loaded_loop0.body key1 iter1 equal1)
    (iter, equal)

/-- [frazil_large::dealer::loaded]: loop body 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.loaded_loop1.body
  (key1 : Slice Std.I64) (turns : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (turned : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turned)
  | some k =>
    let i ← Array.index_usize profile.PLACES 0#usize
    let turn ← k / i
    let i1 ← Array.index_usize profile.PLACES 0#usize
    let i2 ← k % i1
    let i3 ← i2 % 256#usize
    let i4 ← i2 - i3
    let i5 ← i2 + 256#usize
    let i6 ← i5 - turn
    let i7 ← i6 % 256#usize
    let i8 ← i4 + i7
    let i9 ← Slice.index_usize key1 i8
    let i10 ← lift (IScalar.cast .I32 i9)
    let x ← mldsa.ring.from_signed i10
    let i11 ← i2 % 256#usize
    let x1 ← if i11 < turn
             then mldsa.ring.sub 0#u32 x
             else ok x
    let i12 ← i2 % turns
    let (s, plane_mut_back) ←
      large_engine.base.Planes.plane_mut
        large_engine.base.Q.Insts.Large_engineBaseBaseU32 turned i12
    let i13 ← turn * each
    let i14 ← i2 / turns
    let i15 ← i13 + i14
    let s1 ← Slice.update s i15 x1
    let p := plane_mut_back s1
    ok (cont (iter1, p))

/-- [frazil_large::dealer::loaded]: loop 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.loaded_loop1
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice Std.I64)
  (turns : Std.Usize) (each : Std.Usize)
  (turned : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result (large_engine.base.Planes large_engine.base.Q Std.U32)
  := do
  loop
    (fun (iter1, turned1) => dealer.loaded_loop1.body key1 turns each iter1
      turned1)
    (iter, turned)

/-- [frazil_large::dealer::loaded]:
    Source: 'frazil-large/src/dealer.rs' -/
def _root_.frazil_large.dealer.loaded
  (p : profile.Profile) (key1 : Slice Std.I64) :
  Result ((large_engine.base.Planes large_engine.base.Small Std.U32) ×
    (large_engine.base.Planes large_engine.base.Q Std.U32))
  := do
  let turns ← profile.Profile.turns p
  let each ← profile.Profile.bundles p
  let i ← 8#usize * p.terms.slots
  let equal ←
    large_engine.base.Planes.new
      large_engine.base.Small.Insts.Large_engineBaseBaseU32 i profile.BOTH
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let turned ←
    large_engine.base.Planes.new
      large_engine.base.Q.Insts.Large_engineBaseBaseU32 p.terms.slots i1
  let i2 ← p.terms.slots * profile.BOTH
  let equal1 ← dealer.loaded_loop0 { start := 0#usize, «end» := i2 } key1 equal
  let i3 ← Array.index_usize profile.PLACES 0#usize
  let i4 ← turns * i3
  let turned1 ←
    dealer.loaded_loop1 { start := 0#usize, «end» := i4 } key1 turns each
      turned
  ok (equal1, turned1)

/-- [frazil_large::dealer::dealt]: loop body 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.dealt_loop0.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (key1 : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (parts : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 11#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × (zeroize.Zeroizing (Array
    (Array Std.U32 256#usize) 11#usize))) (mldsa.keccak.Stream ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) × (zeroize.Zeroizing (Array
    (Array Std.U32 256#usize) 11#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, key1, parts))
  | some i =>
    let (i1, s1) ← dealer.small s
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) key1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i
    let v1 := index_mut_back i1
    let key2 := deref_mut_back v1
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) key2
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v2 i
    let i3 ← lift (IScalar.cast .I32 i2)
    let i4 ← mldsa.ring.from_signed i3
    let (a, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 11#usize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        parts
    let i5 ← i / 256#usize
    let i6 ← i % 256#usize
    let (a1, index_mut_back1) ← Array.index_mut_usize a i5
    let a2 ← Array.update a1 i6 i4
    let a3 := index_mut_back1 a2
    let z := deref_mut_back1 a3
    ok (cont (iter1, s1, key2, z))

/-- [frazil_large::dealer::dealt]: loop 0:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.dealt_loop0
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (key1 : zeroize.Zeroizing (alloc.vec.Vec Std.I64))
  (parts : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 11#usize)) :
  Result (mldsa.keccak.Stream × (zeroize.Zeroizing (alloc.vec.Vec Std.I64)) ×
    (zeroize.Zeroizing (Array (Array Std.U32 256#usize) 11#usize)))
  := do
  loop
    (fun (iter1, s1, key2, parts1) => dealer.dealt_loop0.body iter1 s1 key2
      parts1)
    (iter, s, key1, parts)

/-- [frazil_large::dealer::dealt]: loop body 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.dealt_loop1.body
  (parts : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 11#usize))
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize t i
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 11#usize (Array.Insts.ZeroizeZeroize
        256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)))
        parts
    let i1 ← 5#usize + i
    let a2 ← Array.index_usize a1 i1
    let a3 ← mldsa.ring.add_assign a a2
    let t1 := index_mut_back a3
    let a4 ← Array.index_usize t1 i
    let s ← lift (Array.to_slice a4)
    ct.open_slice core.marker.CopyU32 s
    ok (cont (iter1, t1))

/-- [frazil_large::dealer::dealt]: loop 1:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.dealt_loop1
  (iter : core.ops.range.Range Std.Usize)
  (parts : zeroize.Zeroizing (Array (Array Std.U32 256#usize) 11#usize))
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t1) => dealer.dealt_loop1.body parts iter1 t1)
    (iter, t)

/-- [frazil_large::dealer::dealt]: loop body 2:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.dealt_loop2.body
  (gamma : zeroize.Zeroizing (Array Std.I64 128#usize))
  (iter : core.ops.range.Range Std.Usize)
  (high : large_engine.base.Planes large_engine.base.Wide Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (large_engine.base.Planes large_engine.base.Wide Std.U64))
    (large_engine.base.Planes large_engine.base.Wide Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done high)
  | some i =>
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) gamma
    let i1 ← Array.index_usize a i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        high.data i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let v := index_mut_back i2
    ok (cont (iter1, { high with data := v }))

/-- [frazil_large::dealer::dealt]: loop 2:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.dealt_loop2
  (iter : core.ops.range.Range Std.Usize)
  (gamma : zeroize.Zeroizing (Array Std.I64 128#usize))
  (high : large_engine.base.Planes large_engine.base.Wide Std.U64) :
  Result (large_engine.base.Planes large_engine.base.Wide Std.U64)
  := do
  loop
    (fun (iter1, high1) => dealer.dealt_loop2.body gamma iter1 high1)
    (iter, high)

/-- [frazil_large::dealer::dealt]: loop body 3:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop_body]
def _root_.frazil_large.dealer.dealt_loop3.body
  (group : key.Group) (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Small
  Std.U32))
  (second : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Wide
  Std.U64))
  (third : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q
  Std.U32)) (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (large_engine.base.Planes large_engine.base.Small Std.U32)) ×
    (alloc.vec.Vec (large_engine.base.Planes large_engine.base.Wide Std.U64)) ×
    (alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q Std.U32)) ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← key.GROUP_BYTES
    let i1 ← key.VECTOR_BYTES
    let i2 ← i + i1
    let i3 ← i2 + 96#usize
    let v := alloc.vec.Vec.with_capacity Std.U8 i3
    let b ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b
    let v2 ← key.Group.encode group
    let s := alloc.vec.Vec.deref v2
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let b1 := deref_mut_back v3
    let (v4, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b1
    let i4 ← lift (UScalar.cast .U8 j)
    let v5 ← alloc.vec.Vec.push v4 i4
    let (p, first1) ← alloc.vec.Vec.remove Global first 0#usize
    let (p1, second1) ← alloc.vec.Vec.remove Global second 0#usize
    let (p2, third1) ← alloc.vec.Vec.remove Global third 0#usize
    let b2 := deref_mut_back1 v5
    let (v6, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b2
    let v7 ← key.Vectors.put { ring := p, gamma := p1, turns := p2 } v6
    let b3 := deref_mut_back2 v7
    let v8 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b3
    let s1 := alloc.vec.Vec.deref v8
    let «end» ← dealer.ending s1
    let (v9, deref_mut_back3) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) b3
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) «end»
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9 s2
    let b4 := deref_mut_back3 v10
    let out1 ← alloc.vec.Vec.push out b4
    ok (cont (iter1, first1, second1, third1, out1))

/-- [frazil_large::dealer::dealt]: loop 3:
    Source: 'frazil-large/src/dealer.rs' -/
@[rust_loop]
def _root_.frazil_large.dealer.dealt_loop3
  (iter : core.ops.range.Range Std.Usize) (group : key.Group)
  (first : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Small
  Std.U32))
  (second : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Wide
  Std.U64))
  (third : alloc.vec.Vec (large_engine.base.Planes large_engine.base.Q
  Std.U32)) (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, first1, second1, third1, out1) => dealer.dealt_loop3.body
      group iter1 first1 second1 third1 out1)
    (iter, first, second, third, out)

/-- [frazil_large::dealer::dealt]:
    Source: 'frazil-large/src/dealer.rs' -/
def _root_.frazil_large.dealer.dealt
  (p : profile.Profile) (setup : Array Std.U8 64#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) × (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) seed_engine.Abort)
  := do
  let s ← lift (Array.to_slice fresh)
  let a ← profile.Profile.encode p
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice setup)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← seed_engine.hash.oracle (Rust.toStr "frazil-large/deal") s3
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 profile.BOTH
  let key1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) v
  let a1 := Array.repeat 256#usize 0#u32
  let a2 := Array.repeat 11#usize a1
  let parts ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 11#usize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) a2
  let (s5, key2, parts1) ←
    dealer.dealt_loop0 { start := 0#usize, «end» := profile.BOTH } s4 key1
      parts
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes)) key2
  let s6 := alloc.vec.Vec.deref v1
  let a3 ← dealer.correlation s6
  let gamma ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
      (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a3
  let a4 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      128#usize (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes))
      gamma
  let b ← dealer.meets a4
  let b1 ← ct.open core.core.marker.CopyBool b
  if b1
  then
    let rho := Array.repeat 32#usize 0#u8
    let salt := Array.repeat 64#usize 0#u8
    let a5 := Array.repeat 256#usize 0#u32
    let t := Array.repeat 6#usize a5
    let (s7, to_slice_mut_back) ← lift (Array.to_slice_mut rho)
    let (s8, s9) ← mldsa.keccak.Stream.squeeze s5 s7
    let (s10, to_slice_mut_back1) ← lift (Array.to_slice_mut salt)
    let (s11, s12) ← mldsa.keccak.Stream.squeeze s8 s10
    let rho1 := to_slice_mut_back s9
    let a6 ←
      ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) rho1
    let (a7, whole) ← mldsa.sample.try_expand_a mldsa.params.Set.MlDsa65 a6
    if whole
    then
      let a8 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 11#usize (Array.Insts.ZeroizeZeroize
          256#usize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes))) parts1
      let s13 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.U32
          256#usize))) a8 { «end» := 5#usize }
      let (s14, to_slice_mut_back2) ← lift (Array.to_slice_mut t)
      let s15 ← mldsa.ring.Matrix.times a7 s13 s14
      let t1 := to_slice_mut_back2 s15
      let salt1 := to_slice_mut_back1 s12
      let t2 ←
        dealer.dealt_loop1 { start := 0#usize, «end» := 6#usize } parts1 t1
      let a9 ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) salt1
      let a10 ←
        ct.open (Array.Insts.CoreMarkerCopy 32#usize core.marker.CopyU8) rho1
      let o ← key.Group.new p (Array.make 2#usize [ setup, a9 ]) a10 t2
      let r ← core.option.Option.ok_or o seed_engine.Abort.Test
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (b2, p1) ←
          if p.absent
          then
            do
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                I64.Insts.ZeroizeDefaultIsZeroes)) key2
            let s16 := alloc.vec.Vec.deref v2
            let p2 ← dealer.single s16
            ok (true, p2)
          else
            do
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                I64.Insts.ZeroizeDefaultIsZeroes)) key2
            let s16 := alloc.vec.Vec.deref v2
            let p2 ← dealer.loaded p s16
            ok (false, p2)
        let high ←
          large_engine.base.Planes.new
            large_engine.base.Wide.Insts.Large_engineBaseBaseU64 8#usize
            profile.GAMMA
        let (equal, turned) := p1
        let high1 ←
          dealer.dealt_loop2 { start := 0#usize, «end» := profile.GAMMA } gamma
            high
        let (first, s16) ←
          dealer.share large_engine.base.Small.Insts.Large_engineBaseBaseU32
            { p with absent := b2 } equal s11
        let (second, s17) ←
          dealer.share large_engine.base.Wide.Insts.Large_engineBaseBaseU64
            { p with absent := b2 } high1 s16
        let (third, _) ←
          dealer.share large_engine.base.Q.Insts.Large_engineBaseBaseU32
            { p with absent := b2 } turned s17
        let out :=
          alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec
            Std.U8)) p.terms.n
        let out1 ←
          dealer.dealt_loop3 { start := 0#usize, «end» := p.terms.n } val first
            second third out
        ok (core.result.Result.Ok (out1, key2))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) ×
          (zeroize.Zeroizing (alloc.vec.Vec Std.I64))) (core.convert.FromSame
          seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Test)
  else ok (core.result.Result.Err seed_engine.Abort.Test)

/-- [frazil_large::dealer::deal]:
    Source: 'frazil-large/src/dealer.rs' -/
def _root_.frazil_large.dealer.deal
  (profile1 : profile.Profile) (terms : large_engine.points.Terms)
  (setup : Array Std.U8 64#usize) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) seed_engine.Abort)
  := do
  let b ← profile.Profile.valid profile1
  if b
  then
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        large_engine.points.Terms.Insts.CoreCmpPartialEqTerms profile1.terms
        terms
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice fresh)
      let s1 ← lift (Array.to_slice a)
      let b2 ← seed_engine.hash.same s s1
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        let r ← dealer.dealt profile1 setup fresh
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (v, _) := val
          ok (core.result.Result.Ok v)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
            (core.convert.FromSame seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [frazil_large::dealer::take]:
    Source: 'frazil-large/src/dealer.rs' -/
def _root_.frazil_large.dealer.take
  (t : (profile.Profile × (Slice (alloc.vec.Vec Std.U8)) ×
  large_engine.keys.Keys × (Array Std.U8 64#usize)))
  (stored : Slice (Array Std.U8 64#usize)) (dealt : Slice Std.U8)
  (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let (profile1, kems, keys, dealer1) := t
  let i := Slice.len dealt
  let i1 ← key.GROUP_BYTES
  let i2 ← i1 + 64#usize
  if i <= i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i3 := Slice.len dealt
    let i4 ← i3 - 64#usize
    let (dealt1, «end») ← core.slice.Slice.split_at dealt i4
    let z ← dealer.ending dealt1
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let b ← seed_engine.hash.same s «end»
    if b
    then
      let i5 ← key.GROUP_BYTES
      let i6 ← i5 + 1#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i6 }
      ct.open_slice core.marker.CopyU8 s1
      let i7 ← key.GROUP_BYTES
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i7 }
      let r ← key.Group.decode s2
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b1 ←
          profile.Profile.Insts.CoreCmpPartialEqProfile.eq val.profile profile1
        let named : Bool ←
          if b1
          then
            do
            let b2 ← profile.Profile.fits profile1 keys
            if b2
            then
              let a1 ← large_engine.keys.Keys.impl.name keys
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                val.setup a1
            else ok false
          else ok false
        if named
        then
          let b2 ← key.listed keys kems
          if b2
          then
            let i8 ← key.GROUP_BYTES
            let i9 ← Slice.index_usize dealt1 i8
            let i10 ← lift (UScalar.cast .Usize i9)
            let i11 ← large_engine.keys.Keys.impl.me keys
            if i10 != i11
            then ok (core.result.Result.Err seed_engine.Abort.Order)
            else
              let s3 ← lift (Array.to_slice dealer1)
              let i12 ← key.GROUP_BYTES
              let s4 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
                  { «end» := i12 }
              let s5 ← lift (Array.to_slice (Array.make 2#usize [ s3, s4 ]))
              let a1 ← seed_engine.hash.digest (Rust.toStr "frazil-large/dealt") s5
              let b3 ←
                core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray
                  64#usize core.cmp.PartialEqU8) stored a1
              if b3
              then ok (core.result.Result.Err seed_engine.Abort.Used)
              else
                let b4 ←
                  core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray
                    64#usize core.cmp.PartialEqU8) stored val.tr
                if b4
                then ok (core.result.Result.Err seed_engine.Abort.Used)
                else
                  let i13 ← key.GROUP_BYTES
                  let i14 ← i13 + 1#usize
                  let s6 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      dealt1 { start := i14 }
                  let r1 ← key.Vectors.take profile1 s6
                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                  match cf1 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let s7 ←
                      key.Share.new { val with kid := a1 } keys val1 fresh
                    ok (core.result.Result.Ok s7)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      key.Share (core.convert.FromSame seed_engine.Abort)
                      residual
          else ok (core.result.Result.Err seed_engine.Abort.Order)
        else ok (core.result.Result.Err seed_engine.Abort.Order)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Malformed)

end frazil_large
