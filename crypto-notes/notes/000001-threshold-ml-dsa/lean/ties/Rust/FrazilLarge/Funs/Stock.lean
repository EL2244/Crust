-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLarge.Types
import Rust.FrazilLarge.Funs.CoreSrcArrayEquality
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

/-- [frazil_large::stock::{frazil_large::stock::Load}::new]: loop body 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Load.new_loop.body
  (v : alloc.vec.Vec Std.U32) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (turns : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done turns)
  | some i =>
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i1 ← 2#usize * each
    let i2 ← i / each
    let i3 ← i1 * i2
    let i4 ← i % each
    let «at» ← i3 + i4
    let i5 ← mldsa.ring.sub 0#u32 x
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) turns
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 «at»
    let v2 := index_mut_back i5
    let turns1 := deref_mut_back v2
    let (v3, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) turns1
    let i6 ← «at» + each
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v3 i6
    let v4 := index_mut_back1 x
    let turns2 := deref_mut_back1 v4
    ok (cont (iter1, turns2))

/-- [frazil_large::stock::{frazil_large::stock::Load}::new]: loop 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Load.new_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (each : Std.Usize) (turns : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, turns1) => stock.Load.new_loop.body v each iter1 turns1)
    (iter, turns)

/-- [frazil_large::stock::{frazil_large::stock::Load}::new]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Load.new
  (digest : Array Std.U8 64#usize) (profile1 : profile.Profile)
  (ring : large_engine.base.Planes large_engine.base.Small Std.U32)
  (bundles : large_engine.base.Planes large_engine.base.Q Std.U32) :
  Result stock.Load
  := do
  let i ← profile.Profile.turns profile1
  let each ← 256#usize / i
  let i1 ← 2#usize * bundles.count
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let turns ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let turns1 ←
    stock.Load.new_loop { start := 0#usize, «end» := bundles.count }
      bundles.data each turns
  ok { digest, profile := profile1, ring, turns := turns1 }

/-- [frazil_large::stock::begins]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.begins
  (digest : Array Std.U8 64#usize) (first : Slice Std.U8) : Result Bool := do
  let i := Slice.len first
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
      { «end» := i }
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s first

/-- [frazil_large::stock::E]
    Source: 'frazil-large/src/stock.rs' -/
@[global_simps, irreducible]
def _root_.frazil_large.stock.E : seed_engine.small.Small := { m := 8#usize, low := 27#u8 }

/-- [frazil_large::stock::{frazil_large::stock::Kit}::bit]: loop body 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Kit.bit_loop.body
  (self : stock.Kit) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (parts : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some c =>
    let i ← 2#usize * c
    let i1 ← j / 64#usize
    let i2 ← i + i1
    let i3 ← Array.index_usize self.bits i2
    let i4 ← j % 64#usize
    let i5 ← i3 >>> i4
    let (k, index_mut_back) ← Array.index_mut_usize parts c
    let i6 ← lift (i5 &&& 1#u64)
    let a ← Array.update k 0#usize i6
    let a1 := index_mut_back a
    ok (cont (iter1, a1))

/-- [frazil_large::stock::{frazil_large::stock::Kit}::bit]: loop 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Kit.bit_loop
  (iter : core.ops.range.Range Std.Usize) (self : stock.Kit) (j : Std.Usize)
  (parts : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, parts1) => stock.Kit.bit_loop.body self j iter1 parts1)
    (iter, parts)

/-- [frazil_large::stock::{frazil_large::stock::Kit}::bit]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Kit.bit
  (self : stock.Kit) (j : Std.Usize) : Result seed_engine.k.K := do
  let parts := Array.repeat 8#usize seed_engine.k.K.ZERO
  let parts1 ←
    stock.Kit.bit_loop { start := 0#usize, «end» := 8#usize } self j parts
  let a ← seed_engine.k.K.powers stock.E
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice parts1)
  let out ← seed_engine.k.K.dot s s1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) parts1
  ok out

/-- [frazil_large::stock::{impl core::ops::drop::Drop for frazil_large::stock::Attempt}::drop]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Attempt.Insts.CoreOpsDropDrop.drop
  (self : stock.Attempt) : Result stock.Attempt := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.u
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.mu
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.blinds
  ok { self with u := v, mu := v1, blinds := v2 }

/-- Trait implementation: [frazil_large::stock::{impl core::ops::drop::Drop for frazil_large::stock::Attempt}]
    Source: 'frazil-large/src/stock.rs' -/
@[reducible]
def _root_.frazil_large.stock.Attempt.Insts.CoreOpsDropDrop : core.ops.drop.Drop stock.Attempt := {
  drop := stock.Attempt.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_large::stock::{impl core::ops::drop::Drop for frazil_large::stock::Kit}::drop]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Kit.Insts.CoreOpsDropDrop.drop
  (self : stock.Kit) : Result stock.Kit := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.rho
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.cover
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.bits
  ok { self with rho := a, cover := a1, bits := a2 }

/-- Trait implementation: [frazil_large::stock::{impl core::ops::drop::Drop for frazil_large::stock::Kit}]
    Source: 'frazil-large/src/stock.rs' -/
@[reducible]
def _root_.frazil_large.stock.Kit.Insts.CoreOpsDropDrop : core.ops.drop.Drop stock.Kit := {
  drop := stock.Kit.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_large::stock::{frazil_large::stock::Attempt}::of]: loop body 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Attempt.of_loop0.body
  (x : items.Nonces) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (u : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (items.Nonces × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, u))
  | some c =>
    let i ← 64#usize * c
    let i1 ← c + 1#usize
    let i2 ← 64#usize * i1
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) u { start := i, «end» := i2 }
    let s1 ←
      large_engine.base.Planes.plane
        large_engine.base.Small.Insts.Large_engineBaseBaseU32 x.u c
    let i3 ← first + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) s1 { start := first, «end» := i3 }
    let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s2
    let u1 := index_mut_back s3
    ok (cont (iter1, u1))

/-- [frazil_large::stock::{frazil_large::stock::Attempt}::of]: loop 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Attempt.of_loop0
  (iter : core.ops.range.Range Std.Usize) (x : items.Nonces)
  (first : Std.Usize) (u : alloc.vec.Vec Std.U32) :
  Result (items.Nonces × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, u1) => stock.Attempt.of_loop0.body x first iter1 u1)
    (iter, u)

/-- [frazil_large::stock::{frazil_large::stock::Attempt}::of]: loop body 2:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Attempt.of_loop1_loop0.body
  (i : Std.Usize) (x : items.Nonces) (a : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (items.Nonces × (Array seed_engine.k.K 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, parts))
  | some c =>
    let parts1 ← Array.update parts c seed_engine.k.K.ZERO
    let (k, index_mut_back) ← Array.index_mut_usize parts1 c
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut k)
    let s1 ←
      large_engine.base.Planes.plane
        large_engine.base.Bit.Insts.Large_engineBaseBaseU64 x.whole c
    let i2 ← i + 1#usize
    let i3 ← i2 * a
    let i4 ← i3 + i1
    let i5 ← profile.WHOLE * i4
    let s2 ←
      large_engine.base.Bit.Insts.Large_engineBaseBaseU64.add_lanes s 0#usize
        s1 i5 profile.WHOLE
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil_large::stock::{frazil_large::stock::Attempt}::of]: loop 2:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Attempt.of_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (x : items.Nonces)
  (a : Std.Usize) (parts : Array seed_engine.k.K 8#usize) (i1 : Std.Usize) :
  Result (items.Nonces × (Array seed_engine.k.K 8#usize))
  := do
  loop
    (fun (iter1, parts1) => stock.Attempt.of_loop1_loop0.body i x a i1 iter1
      parts1)
    (iter, parts)

/-- [frazil_large::stock::{frazil_large::stock::Attempt}::of]: loop body 1:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Attempt.of_loop1.body
  (i : Std.Usize) (a : Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) (x : items.Nonces)
  (whole : alloc.vec.Vec seed_engine.k.K)
  (parts : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Nonces ×
    (alloc.vec.Vec seed_engine.k.K) × (Array seed_engine.k.K 8#usize))
    (items.Nonces × (alloc.vec.Vec seed_engine.k.K) × (Array seed_engine.k.K
    8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, whole, parts))
  | some i1 =>
    let (x1, parts1) ←
      stock.Attempt.of_loop1_loop0 { start := 0#usize, «end» := 8#usize } i x a
        parts i1
    let s ← lift (Array.to_slice z)
    let s1 ← lift (Array.to_slice parts1)
    let k ← seed_engine.k.K.dot s s1
    let i2 ← i1 + i
    let i3 ← i + 1#usize
    let i4 ← i2 % i3
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) whole i4
    let whole1 := index_mut_back k
    ok (cont (iter1, x1, whole1, parts1))

/-- [frazil_large::stock::{frazil_large::stock::Attempt}::of]: loop 1:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Attempt.of_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (x : items.Nonces)
  (a : Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (whole : alloc.vec.Vec seed_engine.k.K)
  (parts : Array seed_engine.k.K 8#usize) :
  Result (items.Nonces × (alloc.vec.Vec seed_engine.k.K) × (Array
    seed_engine.k.K 8#usize))
  := do
  loop
    (fun (iter1, x1, whole1, parts1) => stock.Attempt.of_loop1.body i a z iter1
      x1 whole1 parts1)
    (iter, x, whole, parts)

/-- [frazil_large::stock::{frazil_large::stock::Attempt}::of]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Attempt.of
  (p : profile.Profile) (x : items.Nonces) (sets : Std.Usize) (a : Std.Usize) :
  Result (stock.Attempt × (zeroize.Zeroizing seed_engine.k.K))
  := do
  let i ← profile.Profile.values p
  let i1 ← a % i
  let i2 ← sets * i1
  let i3 ← profile.Profile.values p
  let i4 ← a / i3
  let i5 ← i2 + i4
  let first ← 64#usize * i5
  let z ← seed_engine.k.K.powers stock.E
  let u ← alloc.vec.from_elem core.clone.CloneU32 0#u32 512#usize
  let i6 ← p.t + 1#usize
  let whole ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO i6
  let parts := Array.repeat 8#usize seed_engine.k.K.ZERO
  let (x1, u1) ←
    stock.Attempt.of_loop0 { start := 0#usize, «end» := 8#usize } x first u
  let i7 := alloc.vec.Vec.len whole
  let (x2, whole1, parts1) ←
    stock.Attempt.of_loop1 { start := 0#usize, «end» := i7 } p.t x1 a z whole
      parts
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) parts1
  let i8 ← profile.Profile.bundles p
  let i9 ← i8 * a
  let i10 ← profile.Profile.bundles p
  let i11 ← a + 1#usize
  let i12 ← i10 * i11
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
      x2.mu.data { start := i9, «end» := i12 }
  let mu ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      whole1 p.t
  let z1 ←
    zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k
  let (k1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) whole1 p.t
  let k2 ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes k1
  let whole2 := index_mut_back k2
  let whole3 ← alloc.vec.Vec.truncate Global whole2 p.t
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 64#usize 0#u8
  ok
    ({
       u := u1,
       mu,
       blinds := whole3,
       w := (alloc.vec.Vec.new Std.U16),
       d := a1,
       load := a2
     }, z1)

/-- [frazil_large::stock::{frazil_large::stock::Kit}::of]: loop body 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Kit.of_loop.body
  (x : items.Kits) (sets : Std.Usize) (y : Std.Usize) (v : Std.Usize)
  (set : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U64 8#usize) (a1 : Array Std.U64 8#usize)
  (a2 : Array Std.U64 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    8#usize) × (Array Std.U64 8#usize) × (Array Std.U64 16#usize)) ((Array
    Std.U64 8#usize) × (Array Std.U64 8#usize) × (Array Std.U64 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, a1, a2))
  | some c =>
    let s ←
      large_engine.base.Planes.plane
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 x.rho c
    let i ← v / 4#usize
    let i1 ← i * sets
    let i2 ← i1 + set
    let i3 ← Slice.index_usize s i2
    let s1 ←
      large_engine.base.Planes.plane
        large_engine.base.Wide.Insts.Large_engineBaseBaseU64 x.cover c
    let i4 ← Slice.index_usize s1 y
    let a3 ← Array.update a c i3
    let a4 ← Array.update a1 c i4
    let i5 ← 2#usize * c
    let i6 ← 2#usize * c
    let i7 ← i6 + 2#usize
    let (s2, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) a2
        { start := i5, «end» := i7 }
    let s3 ←
      large_engine.base.Planes.plane
        large_engine.base.Bit.Insts.Large_engineBaseBaseU64 x.bits c
    let i8 ← profile.CELLS / 64#usize
    let i9 ← sets * v
    let i10 ← i9 + set
    let i11 ← i8 * i10
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s3
        { start := i11 }
    let s5 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64) s4
        { «end» := 2#usize }
    let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s2 s5
    let a5 := index_mut_back s6
    ok (cont (iter1, a3, a4, a5))

/-- [frazil_large::stock::{frazil_large::stock::Kit}::of]: loop 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Kit.of_loop
  (iter : core.ops.range.Range Std.Usize) (x : items.Kits) (sets : Std.Usize)
  (y : Std.Usize) (v : Std.Usize) (set : Std.Usize) (a : Array Std.U64 8#usize)
  (a1 : Array Std.U64 8#usize) (a2 : Array Std.U64 16#usize) :
  Result ((Array Std.U64 8#usize) × (Array Std.U64 8#usize) × (Array Std.U64
    16#usize))
  := do
  loop
    (fun (iter1, a3, a4, a5) => stock.Kit.of_loop.body x sets y v set iter1 a3
      a4 a5)
    (iter, a, a1, a2)

/-- [frazil_large::stock::{frazil_large::stock::Kit}::of]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Kit.of
  (p : profile.Profile) (x : items.Kits) (sets : Std.Usize) (y : Std.Usize) :
  Result stock.Kit
  := do
  let i ← profile.Profile.values p
  let v ← y % i
  let i1 ← profile.Profile.values p
  let set ← y / i1
  let a := Array.repeat 8#usize 0#u64
  let i2 ← v % 4#usize
  let a1 := Array.repeat 8#usize 0#u64
  let a2 := Array.repeat 16#usize 0#u64
  let (a3, a4, a5) ←
    stock.Kit.of_loop { start := 0#usize, «end» := 8#usize } x sets y v set a
      a1 a2
  ok { rho := a3, lane := i2, cover := a4, bits := a5 }

/-- [frazil_large::stock::{impl core::default::Default for frazil_large::stock::Stock}::default]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Stock.Insts.CoreDefaultDefault.default : Result stock.Stock := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default stock.Held
  ok v

/-- Trait implementation: [frazil_large::stock::{impl core::default::Default for frazil_large::stock::Stock}]
    Source: 'frazil-large/src/stock.rs' -/
@[reducible]
def _root_.frazil_large.stock.Stock.Insts.CoreDefaultDefault : core.default.Default stock.Stock
  := {
  default := stock.Stock.Insts.CoreDefaultDefault.default
}

/-- [frazil_large::stock::{frazil_large::stock::Stock}::batch]: loop body 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Stock.batch_loop.body
  (v : alloc.vec.Vec stock.Held) (first : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let b1 := core.option.Option.is_none out
    if b1
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          v b
      let b2 ← stock.begins h.digest first
      if b2
      then ok (cont (iter1, o))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_large::stock::{frazil_large::stock::Stock}::batch]: loop 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Stock.batch_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec stock.Held)
  (first : Slice Std.U8) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => stock.Stock.batch_loop.body v first iter1 out1)
    (iter, out)

/-- [frazil_large::stock::{frazil_large::stock::Stock}::batch]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Stock.batch
  (self : stock.Stock) (first : Slice Std.U8) : Result (Option Std.Usize) := do
  let i := alloc.vec.Vec.len self
  stock.Stock.batch_loop { start := 0#usize, «end» := i } self first none

/-- [frazil_large::stock::{frazil_large::stock::Stock}::count]: loop body 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Stock.count_loop0.body
  (v : alloc.vec.Vec (Option stock.Attempt))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize)) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        stock.Attempt)) v i
    let b := core.option.Option.is_some o1
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← Array.index_usize out 0#usize
    let i3 ← i2 + i1
    let a ← Array.update out 0#usize i3
    ok (cont (iter1, a))

/-- [frazil_large::stock::{frazil_large::stock::Stock}::count]: loop 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Stock.count_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Attempt)) (out : Array Std.Usize 2#usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, out1) => stock.Stock.count_loop0.body v iter1 out1)
    (iter, out)

/-- [frazil_large::stock::{frazil_large::stock::Stock}::count]: loop body 1:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Stock.count_loop1.body
  (v : alloc.vec.Vec (Option stock.Kit))
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.Usize 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    2#usize)) (Array Std.Usize 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        stock.Kit)) v i
    let b := core.option.Option.is_some o1
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let i2 ← Array.index_usize out 1#usize
    let i3 ← i2 + i1
    let a ← Array.update out 1#usize i3
    ok (cont (iter1, a))

/-- [frazil_large::stock::{frazil_large::stock::Stock}::count]: loop 1:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Stock.count_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option stock.Kit)) (out : Array Std.Usize 2#usize) :
  Result (Array Std.Usize 2#usize)
  := do
  loop
    (fun (iter1, out1) => stock.Stock.count_loop1.body v iter1 out1)
    (iter, out)

/-- [frazil_large::stock::{frazil_large::stock::Stock}::count]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Stock.count
  (self : stock.Stock) (b : Std.Usize) : Result (Array Std.Usize 2#usize) := do
  let held ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held) self
      b
  let out := Array.repeat 2#usize 0#usize
  let i := alloc.vec.Vec.len held.attempts
  let out1 ←
    stock.Stock.count_loop0 { start := 0#usize, «end» := i } held.attempts out
  let i1 := alloc.vec.Vec.len held.kits
  stock.Stock.count_loop1 { start := 0#usize, «end» := i1 } held.kits out1

/-- [frazil_large::stock::{frazil_large::stock::Stock}::sweep]: loop body 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop_body]
def _root_.frazil_large.stock.Stock.sweep_loop.body
  (lent : Slice (Array Std.U8 64#usize)) (self : stock.Stock) (b : Std.Usize) :
  Result (ControlFlow (stock.Stock × Std.Usize) (alloc.vec.Vec stock.Held))
  := do
  let i := alloc.vec.Vec.len self
  if b < i
  then
    let a ← stock.Stock.count self b
    let a1 := Array.repeat 2#usize 0#usize
    let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize a a1
    if b1
    then
      let h ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice stock.Held)
          self b
      let b2 ←
        core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
          core.cmp.PartialEqU8) lent h.digest
      if b2
      then let b3 ← b + 1#usize
           ok (cont (self, b3))
      else let (_, v) ← alloc.vec.Vec.remove Global self b
           ok (cont (v, b))
    else let b2 ← b + 1#usize
         ok (cont (self, b2))
  else ok (done self)

/-- [frazil_large::stock::{frazil_large::stock::Stock}::sweep]: loop 0:
    Source: 'frazil-large/src/stock.rs' -/
@[rust_loop]
def _root_.frazil_large.stock.Stock.sweep_loop
  (self : stock.Stock) (lent : Slice (Array Std.U8 64#usize)) (b : Std.Usize) :
  Result (alloc.vec.Vec stock.Held)
  := do
  loop
    (fun (self1, b1) => stock.Stock.sweep_loop.body lent self1 b1)
    (self, b)

/-- [frazil_large::stock::{frazil_large::stock::Stock}::sweep]:
    Source: 'frazil-large/src/stock.rs' -/
def _root_.frazil_large.stock.Stock.sweep
  (self : stock.Stock) (lent : Slice (Array Std.U8 64#usize)) :
  Result stock.Stock
  := do
  let v ← stock.Stock.sweep_loop self lent 0#usize
  ok v

end frazil_large
