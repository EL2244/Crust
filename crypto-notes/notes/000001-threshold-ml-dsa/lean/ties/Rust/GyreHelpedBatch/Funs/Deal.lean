-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedBatch.Funs.AllocSrcVecMod
import Rust.GyreHelpedBatch.Funs.Pack
import Rust.GyreHelpedBatch.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::deal::{impl core::clone::Clone for gyre_helped::deal::Use}::clone]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.Use.Insts.CoreCloneClone.clone
  (self : deal.Use) : Result deal.Use := do
  ok self

/-- Trait implementation: [gyre_helped::deal::{impl core::clone::Clone for gyre_helped::deal::Use}]
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
def _root_.gyre_helped.deal.Use.Insts.CoreCloneClone : core.clone.Clone deal.Use := {
  clone := deal.Use.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre_helped::deal::{impl core::marker::Copy for gyre_helped::deal::Use}]
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
def _root_.gyre_helped.deal.Use.Insts.CoreMarkerCopy : core.marker.Copy deal.Use := {
  cloneInst := deal.Use.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre_helped::deal::{impl core::marker::StructuralPartialEq for gyre_helped::deal::Use}]
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
def _root_.gyre_helped.deal.Use.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq deal.Use := {
}

/-- [gyre_helped::deal::{impl core::cmp::PartialEq<gyre_helped::deal::Use> for gyre_helped::deal::Use}::eq]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.Use.Insts.CoreCmpPartialEqUse.eq
  (self : deal.Use) (other : deal.Use) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [gyre_helped::deal::{impl core::cmp::PartialEq<gyre_helped::deal::Use> for gyre_helped::deal::Use}]
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
impl_def deal.Use.Insts.CoreCmpPartialEqUse : core.cmp.PartialEq deal.Use
  deal.Use := {
  eq := deal.Use.Insts.CoreCmpPartialEqUse.eq
  ne := core.cmp.PartialEq.ne.trait_default deal.Use.Insts.CoreCmpPartialEqUse
}

/-- [gyre_helped::deal::{impl core::cmp::Eq for gyre_helped::deal::Use}::assert_fields_are_eq]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.Use.Insts.CoreCmpEq.assert_fields_are_eq
  (self : deal.Use) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre_helped::deal::{impl core::cmp::Eq for gyre_helped::deal::Use}]
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
def _root_.gyre_helped.deal.Use.Insts.CoreCmpEq : core.cmp.Eq deal.Use := {
  partialEqInst := deal.Use.Insts.CoreCmpPartialEqUse
  assert_fields_are_eq := deal.Use.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre_helped::deal::pair_stream]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.pair_stream
  (key1 : Array Std.U8 32#usize) (rid : Array Std.U8 64#usize) (phase : Std.U8)
  (what : deal.Use) (dealer : Std.Usize) (receiver : Std.Usize) :
  Result hash.Stream
  := do
  let tag ←
    match what with
    | deal.Use.Random => ok 0#u8
    | deal.Use.Cover => ok 1#u8
    | deal.Use.Pad => ok 2#u8
  let i ← lift (UScalar.cast .U32 dealer)
  let a ← lift (core.num.U32.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U32 receiver)
  let b ← lift (core.num.U32.to_le_bytes i1)
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        103#u8, 121#u8, 114#u8, 101#u8, 45#u8, 104#u8, 101#u8, 108#u8, 112#u8,
        101#u8, 100#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
        ]))
  let s1 ← lift (Array.to_slice key1)
  let s2 ← lift (Array.to_slice rid)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ phase, tag ]))
  let s4 ← lift (Array.to_slice a)
  let s5 ← lift (Array.to_slice b)
  let s6 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, s5 ]))
  hash.stream s s6

/-- [gyre_helped::deal::dealings]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.dealings
  (geo : pack.Geometry) (n : Std.Usize) : Result Std.Usize := do
  let i ← geo.m - geo.h
  core.num.Usize.div_ceil n i

/-- [gyre_helped::deal::seeded]: loop body 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.seeded_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some t =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        t
    if i1 = j
    then ok (cont (iter1, true))
    else ok (cont (iter1, found))

/-- [gyre_helped::deal::seeded]: loop 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.seeded_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize) (j : Std.Usize)
  (found : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, found1) => deal.seeded_loop.body v i j iter1 found1)
    (iter, found)

/-- [gyre_helped::deal::seeded]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.seeded
  (geo : pack.Geometry) (i : Std.Usize) (j : Std.Usize) : Result Bool := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.Usize)) geo.seeded i
  let i1 := alloc.vec.Vec.len v
  deal.seeded_loop { start := 0#usize, «end» := i1 } geo.seeded i j false

/-- [gyre_helped::deal::solved_at]: loop body 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.solved_at_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some t =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        t
    if i1 = j
    then ok (cont (iter1, t))
    else ok (cont (iter1, «at»))

/-- [gyre_helped::deal::solved_at]: loop 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.solved_at_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize) (j : Std.Usize)
  («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => deal.solved_at_loop.body v i j iter1 at1)
    (iter, «at»)

/-- [gyre_helped::deal::solved_at]:
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
def _root_.gyre_helped.deal.solved_at
  (geo : pack.Geometry) (i : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  deal.solved_at_loop { start := 0#usize, «end» := geo.k } geo.solved i j geo.k

/-- [gyre_helped::deal::{impl core::default::Default for gyre_helped::deal::Own}::default]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.Own.Insts.CoreDefaultDefault.default : Result deal.Own := do
  let v ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  let v1 ← alloc.vec.Vec.Insts.CoreDefaultDefault.default Std.U32
  ok { randoms := v, covers := v1 }

/-- Trait implementation: [gyre_helped::deal::{impl core::default::Default for gyre_helped::deal::Own}]
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
def _root_.gyre_helped.deal.Own.Insts.CoreDefaultDefault : core.default.Default deal.Own := {
  default := deal.Own.Insts.CoreDefaultDefault.default
}

/-- [gyre_helped::deal::{impl core::ops::drop::Drop for gyre_helped::deal::Own}::drop]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.Own.Insts.CoreOpsDropDrop.drop
  (self : deal.Own) : Result deal.Own := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.randoms
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.covers
  ok { randoms := v, covers := v1 }

/-- Trait implementation: [gyre_helped::deal::{impl core::ops::drop::Drop for gyre_helped::deal::Own}]
    Source: 'gyre-helped/src/deal.rs' -/
@[reducible]
def _root_.gyre_helped.deal.Own.Insts.CoreOpsDropDrop : core.ops.drop.Drop deal.Own := {
  drop := deal.Own.Insts.CoreOpsDropDrop.drop
}

/-- [gyre_helped::deal::draw]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.draw
  (stream : Option hash.Stream) : Result (Std.U32 × (Option hash.Stream)) := do
  match stream with
  | none => ok (0#u32, none)
  | some s => let (i, s1) ← hash.uniform s
              ok (i, some s1)

/-- [gyre_helped::deal::sent]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.sent
  (geo : pack.Geometry) (i : Std.Usize) (j : Std.Usize) (randoms : Std.Usize)
  (covers : Std.Usize) :
  Result Std.Usize
  := do
  if i = j
  then ok 0#usize
  else
    let b ← deal.seeded geo i j
    let r ← if b
            then ok 0#usize
            else ok randoms
    let i1 ← deal.solved_at geo i j
    let c ← if i1 < geo.k
            then ok covers
            else ok 0#usize
    r + c

/-- [gyre_helped::deal::deal]: loop body 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.deal_loop0.body
  (m : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (rid : Array Std.U8 64#usize)
  (phase : Std.U8) (randoms : Std.Usize) (covers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (point_streams : alloc.vec.Vec (Option hash.Stream))
  (cover_streams : alloc.vec.Vec (Option hash.Stream))
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option hash.Stream)) × (alloc.vec.Vec (Option hash.Stream)) ×
    (alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32))) ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (Option
    hash.Stream)) × (alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (point_streams, cover_streams, pads, out))
  | some j =>
    let i4 ←
      deal.sent
        {
          m,
          h := i,
          k := i1,
          d := i2,
          to_lanes := v,
          to_points := v1,
          seeded := v2,
          fill := v3,
          solved := v4,
          cover := v5,
          extract := v6
        } i3 j randoms covers
    let v7 := alloc.vec.Vec.with_capacity Std.U32 i4
    let out1 ← alloc.vec.Vec.push out v7
    if j = i3
    then
      let point_streams1 ← alloc.vec.Vec.push point_streams none
      let cover_streams1 ← alloc.vec.Vec.push cover_streams none
      let pads1 ← alloc.vec.Vec.push pads none
      ok (cont (iter1, point_streams1, cover_streams1, pads1, out1))
    else
      let a ← Slice.index_usize keys j
      let s ← deal.pair_stream a rid phase deal.Use.Random i3 j
      let point_streams1 ← alloc.vec.Vec.push point_streams (some s)
      let a1 ← Slice.index_usize keys j
      let s1 ← deal.pair_stream a1 rid phase deal.Use.Cover i3 j
      let cover_streams1 ← alloc.vec.Vec.push cover_streams (some s1)
      let a2 ← Slice.index_usize keys j
      let s2 ← deal.pair_stream a2 rid phase deal.Use.Pad i3 j
      let pads1 ← alloc.vec.Vec.push pads (some s2)
      ok (cont (iter1, point_streams1, cover_streams1, pads1, out1))

/-- [gyre_helped::deal::deal]: loop 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.deal_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i3 : Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (rid : Array Std.U8 64#usize)
  (phase : Std.U8) (randoms : Std.Usize) (covers : Std.Usize)
  (point_streams : alloc.vec.Vec (Option hash.Stream))
  (cover_streams : alloc.vec.Vec (Option hash.Stream))
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (Option
    hash.Stream)) × (alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, point_streams1, cover_streams1, pads1, out1) =>
      deal.deal_loop0.body m i i1 i2 v v1 v2 v3 v4 v5 v6 i3 keys rid phase
      randoms covers iter1 point_streams1 cover_streams1 pads1 out1)
    (iter, point_streams, cover_streams, pads, out)

/-- [gyre_helped::deal::deal]: loop body 2:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.deal_loop1_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (point_streams : alloc.vec.Vec (Option hash.Stream))
  (seeds : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option hash.Stream)) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Option
    hash.Stream)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (point_streams, seeds))
  | some t =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v1
        t
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        hash.Stream)) point_streams i1
    let (i2, o2) ← deal.draw o1
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        seeds t
    let seeds1 := index_mut_back1 i2
    let point_streams1 := index_mut_back o2
    ok (cont (iter1, point_streams1, seeds1))

/-- [gyre_helped::deal::deal]: loop 2:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.deal_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i : Std.Usize)
  (point_streams : alloc.vec.Vec (Option hash.Stream))
  (seeds : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, point_streams1, seeds1) => deal.deal_loop1_loop0.body v i
      iter1 point_streams1 seeds1)
    (iter, point_streams, seeds)

/-- [gyre_helped::deal::deal]: loop body 3:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.deal_loop1_loop1.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (seeds : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v7 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Option hash.Stream)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, out, v7))
  | some j =>
    let b ←
      deal.seeded
        {
          m := i,
          h := i1,
          k := i2,
          d := i3,
          to_lanes := v,
          to_points := v1,
          seeded := v2,
          fill := v3,
          solved := v4,
          cover := v5,
          extract := v6
        } i4 j
    if b
    then ok (cont (iter1, pads, out, v7))
    else
      let v8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) v3 i4
      let v9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v8 j
      let s := alloc.vec.Vec.deref v9
      let s1 := alloc.vec.Vec.deref seeds
      let p ← pack.dot s s1
      if j = i4
      then let v10 ← alloc.vec.Vec.push v7 p
           ok (cont (iter1, pads, out, v10))
      else
        let (v10, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) out j
        let (o1, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option hash.Stream)) pads j
        let (i5, o2) ← deal.draw o1
        let i6 ← mldsa.ring.add p i5
        let v11 ← alloc.vec.Vec.push v10 i6
        let pads1 := index_mut_back1 o2
        let out1 := index_mut_back v11
        ok (cont (iter1, pads1, out1, v7))

/-- [gyre_helped::deal::deal]: loop 3:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.deal_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v7 : alloc.vec.Vec Std.U32)
  (seeds : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, pads1, out1, v8) => deal.deal_loop1_loop1.body i i1 i2 i3 v v1
      v2 v3 v4 v5 v6 i4 seeds iter1 pads1 out1 v8)
    (iter, pads, out, v7)

/-- [gyre_helped::deal::deal]: loop body 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.deal_loop1.body
  (geo : pack.Geometry) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (point_streams : alloc.vec.Vec (Option hash.Stream))
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v7 : alloc.vec.Vec Std.U32)
  (seeds : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option hash.Stream)) × (alloc.vec.Vec (Option hash.Stream)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Option hash.Stream)) ×
    (alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (point_streams, pads, out, v7, seeds))
  | some _ =>
    let i5 ← i3 + 1#usize
    let (point_streams1, seeds1) ←
      deal.deal_loop1_loop0 { start := 0#usize, «end» := i5 } v2 i4
        point_streams seeds
    let (pads1, out1, v8) ←
      deal.deal_loop1_loop1 { start := 0#usize, «end» := geo.m } i i1 i2 i3 v
        v1 v2 v3 v4 v5 v6 i4 pads out v7 seeds1
    ok (cont (iter1, point_streams1, pads1, out1, v8, seeds1))

/-- [gyre_helped::deal::deal]: loop 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.deal_loop1
  (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (point_streams : alloc.vec.Vec (Option hash.Stream))
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v7 : alloc.vec.Vec Std.U32)
  (seeds : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (Option
    hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, point_streams1, pads1, out1, v8, seeds1) =>
      deal.deal_loop1.body geo i i1 i2 i3 v v1 v2 v3 v4 v5 v6 i4 iter1
      point_streams1 pads1 out1 v8 seeds1)
    (iter, point_streams, pads, out, v7, seeds)

/-- [gyre_helped::deal::deal]: loop body 5:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.deal_loop2_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cover_streams : alloc.vec.Vec (Option hash.Stream))
  (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option hash.Stream)) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Option
    hash.Stream)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cover_streams, points))
  | some j =>
    let i5 ←
      deal.solved_at
        {
          m := i,
          h := i1,
          k := i2,
          d := i3,
          to_lanes := v,
          to_points := v1,
          seeded := v2,
          fill := v3,
          solved := v4,
          cover := v5,
          extract := v6
        } i4 j
    let (cover_streams1, i6) ←
      if i5 < i2
      then ok (cover_streams, 0#u32)
      else
        do
        let (o1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option hash.Stream)) cover_streams j
        let (i7, o2) ← deal.draw o1
        let cover_streams2 := index_mut_back o2
        ok (cover_streams2, i7)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        points j
    let points1 := index_mut_back i6
    ok (cont (iter1, cover_streams1, points1))

/-- [gyre_helped::deal::deal]: loop 5:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.deal_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (cover_streams : alloc.vec.Vec (Option hash.Stream))
  (points : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, cover_streams1, points1) => deal.deal_loop2_loop0.body i i1 i2
      i3 v v1 v2 v3 v4 v5 v6 i4 iter1 cover_streams1 points1)
    (iter, cover_streams, points)

/-- [gyre_helped::deal::deal]: loop body 6:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.deal_loop2_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.Usize)
  (points : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v2 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Option hash.Stream)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, out, v2))
  | some t =>
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (alloc.vec.Vec Std.U32))) v1 i
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v3 t
    let s := alloc.vec.Vec.deref v4
    let s1 := alloc.vec.Vec.deref points
    let p ← pack.dot s s1
    let v5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.Usize)) v i
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v5
        t
    if j = i
    then let v6 ← alloc.vec.Vec.push v2 p
         ok (cont (iter1, pads, out, v6))
    else
      let (v6, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) out j
      let (o1, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          hash.Stream)) pads j
      let (i1, o2) ← deal.draw o1
      let i2 ← mldsa.ring.add p i1
      let v7 ← alloc.vec.Vec.push v6 i2
      let pads1 := index_mut_back1 o2
      let out1 := index_mut_back v7
      ok (cont (iter1, pads1, out1, v2))

/-- [gyre_helped::deal::deal]: loop 6:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.deal_loop2_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) (i : Std.Usize)
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v2 : alloc.vec.Vec Std.U32)
  (points : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, pads1, out1, v3) => deal.deal_loop2_loop1.body v v1 i points
      iter1 pads1 out1 v3)
    (iter, pads, out, v2)

/-- [gyre_helped::deal::deal]: loop body 4:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.deal_loop2.body
  (geo : pack.Geometry) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (cover_streams : alloc.vec.Vec (Option hash.Stream))
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v7 : alloc.vec.Vec Std.U32)
  (points : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option hash.Stream)) × (alloc.vec.Vec (Option hash.Stream)) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec (Option hash.Stream)) ×
    (alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32)) × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (cover_streams, pads, out, v7, points))
  | some _ =>
    let (cover_streams1, points1) ←
      deal.deal_loop2_loop0 { start := 0#usize, «end» := geo.m } i i1 i2 i3 v
        v1 v2 v3 v4 v5 v6 i4 cover_streams points
    let (pads1, out1, v8) ←
      deal.deal_loop2_loop1 { start := 0#usize, «end» := i2 } v4 v5 i4 pads out
        v7 points1
    ok (cont (iter1, cover_streams1, pads1, out1, v8, points1))

/-- [gyre_helped::deal::deal]: loop 4:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.deal_loop2
  (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (i4 : Std.Usize)
  (cover_streams : alloc.vec.Vec (Option hash.Stream))
  (pads : alloc.vec.Vec (Option hash.Stream))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (v7 : alloc.vec.Vec Std.U32)
  (points : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec (Option hash.Stream)) × (alloc.vec.Vec (Option
    hash.Stream)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, cover_streams1, pads1, out1, v8, points1) =>
      deal.deal_loop2.body geo i i1 i2 i3 v v1 v2 v3 v4 v5 v6 i4 iter1
      cover_streams1 pads1 out1 v8 points1)
    (iter, cover_streams, pads, out, v7, points)

/-- [gyre_helped::deal::deal]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.deal
  (geo : pack.Geometry) (i : Std.Usize) (keys : Slice (Array Std.U8 32#usize))
  (rid : Array Std.U8 64#usize) (phase : Std.U8) (randoms : Std.Usize)
  (covers : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × deal.Own)
  := do
  let point_streams := alloc.vec.Vec.with_capacity (Option hash.Stream) geo.m
  let cover_streams := alloc.vec.Vec.with_capacity (Option hash.Stream) geo.m
  let pads := alloc.vec.Vec.with_capacity (Option hash.Stream) geo.m
  let out := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) geo.m
  let (point_streams1, cover_streams1, pads1, out1) ←
    deal.deal_loop0 { start := 0#usize, «end» := geo.m } geo.m geo.h 
      geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved
      geo.cover geo.extract i keys rid phase randoms covers point_streams
      cover_streams pads out
  let v := alloc.vec.Vec.with_capacity Std.U32 randoms
  let v1 := alloc.vec.Vec.with_capacity Std.U32 covers
  let i1 ← geo.d + 1#usize
  let seeds ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let (point_streams2, pads2, out2, v2, seeds1) ←
    deal.deal_loop1 geo { start := 0#usize, «end» := randoms } geo.m 
      geo.h geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill
      geo.solved geo.cover geo.extract i point_streams1 pads1 out1 v seeds
  let points ← alloc.vec.from_elem core.clone.CloneU32 0#u32 geo.m
  let (cover_streams2, pads3, out3, v3, points1) ←
    deal.deal_loop2 geo { start := 0#usize, «end» := covers } geo.m geo.h 
      geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved
      geo.cover geo.extract i cover_streams1 pads2 out2 v1 points
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) seeds1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) points1
  let _ ← shows.wipe_whole point_streams2
  let _ ← shows.wipe_whole cover_streams2
  let _ ← shows.wipe_whole pads3
  ok (out3, { randoms := v2, covers := v3 })

/-- [gyre_helped::deal::points_of]: loop body 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.points_of_loop0.body
  (iter : core.ops.range.Range Std.Usize) (r : alloc.vec.Vec Std.U32)
  (s : hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × hash.Stream) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some _ =>
    let (i, s1) ← hash.uniform s
    let r1 ← alloc.vec.Vec.push r i
    ok (cont (iter1, r1, s1))

/-- [gyre_helped::deal::points_of]: loop 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.points_of_loop0
  (iter : core.ops.range.Range Std.Usize) (r : alloc.vec.Vec Std.U32)
  (s : hash.Stream) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, r1, s1) => deal.points_of_loop0.body iter1 r1 s1)
    (iter, r, s)

/-- [gyre_helped::deal::points_of]: loop body 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.points_of_loop1.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (pad : hash.Stream) (c : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec Std.U32) × Std.Usize) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some _ =>
    let i ← Slice.index_usize values «at»
    let (i1, pad1) ← hash.uniform pad
    let i2 ← mldsa.ring.sub i i1
    let c1 ← alloc.vec.Vec.push c i2
    let at1 ← «at» + 1#usize
    ok (cont (iter1, pad1, c1, at1))

/-- [gyre_helped::deal::points_of]: loop 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.points_of_loop1
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (pad : hash.Stream) (c : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pad1, c1, at1) => deal.points_of_loop1.body values iter1 pad1
      c1 at1)
    (iter, pad, c, «at»)

/-- [gyre_helped::deal::points_of]: loop body 2:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.points_of_loop2.body
  (iter : core.ops.range.Range Std.Usize) (c : alloc.vec.Vec Std.U32)
  (s : hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × hash.Stream) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some _ =>
    let (i, s1) ← hash.uniform s
    let c1 ← alloc.vec.Vec.push c i
    ok (cont (iter1, c1, s1))

/-- [gyre_helped::deal::points_of]: loop 2:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.points_of_loop2
  (iter : core.ops.range.Range Std.Usize) (c : alloc.vec.Vec Std.U32)
  (s : hash.Stream) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, c1, s1) => deal.points_of_loop2.body iter1 c1 s1)
    (iter, c, s)

/-- [gyre_helped::deal::points_of]: loop body 3:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.points_of_loop3.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (pad : hash.Stream) (r : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec Std.U32) × Std.Usize) (hash.Stream × (alloc.vec.Vec Std.U32)
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, r, «at»))
  | some _ =>
    let i ← Slice.index_usize values «at»
    let (i1, pad1) ← hash.uniform pad
    let i2 ← mldsa.ring.sub i i1
    let r1 ← alloc.vec.Vec.push r i2
    let at1 ← «at» + 1#usize
    ok (cont (iter1, pad1, r1, at1))

/-- [gyre_helped::deal::points_of]: loop 3:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.points_of_loop3
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (pad : hash.Stream) (r : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (hash.Stream × (alloc.vec.Vec Std.U32) × Std.Usize)
  := do
  loop
    (fun (iter1, pad1, r1, at1) => deal.points_of_loop3.body values iter1 pad1
      r1 at1)
    (iter, pad, r, «at»)

/-- [gyre_helped::deal::points_of]: loop body 4:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.points_of_loop4.body
  (values : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (pad : hash.Stream) (c : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × hash.Stream ×
    (alloc.vec.Vec Std.U32) × Std.Usize) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some _ =>
    let i ← Slice.index_usize values «at»
    let (i1, pad1) ← hash.uniform pad
    let i2 ← mldsa.ring.sub i i1
    let c1 ← alloc.vec.Vec.push c i2
    let at1 ← «at» + 1#usize
    ok (cont (iter1, pad1, c1, at1))

/-- [gyre_helped::deal::points_of]: loop 4:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.points_of_loop4
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (pad : hash.Stream) (c : alloc.vec.Vec Std.U32) («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pad1, c1, at1) => deal.points_of_loop4.body values iter1 pad1
      c1 at1)
    (iter, pad, c, «at»)

/-- [gyre_helped::deal::points_of]: loop body 5:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.points_of_loop5.body
  (iter : core.ops.range.Range Std.Usize) (c : alloc.vec.Vec Std.U32)
  (s : hash.Stream) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × hash.Stream) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some _ =>
    let (i, s1) ← hash.uniform s
    let c1 ← alloc.vec.Vec.push c i
    ok (cont (iter1, c1, s1))

/-- [gyre_helped::deal::points_of]: loop 5:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.points_of_loop5
  (iter : core.ops.range.Range Std.Usize) (c : alloc.vec.Vec Std.U32)
  (s : hash.Stream) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, c1, s1) => deal.points_of_loop5.body iter1 c1 s1)
    (iter, c, s)

/-- [gyre_helped::deal::points_of]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.points_of
  (geo : pack.Geometry) (p : (Std.Usize × Std.Usize))
  (key1 : Array Std.U8 32#usize) (rid : Array Std.U8 64#usize) (phase : Std.U8)
  (values : Slice Std.U32) (p1 : (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let (i, j) := p
  let (randoms, covers) := p1
  let pad ← deal.pair_stream key1 rid phase deal.Use.Pad i j
  let r := alloc.vec.Vec.with_capacity Std.U32 randoms
  let c := alloc.vec.Vec.with_capacity Std.U32 covers
  let b ← deal.seeded geo i j
  if b
  then
    let s ← deal.pair_stream key1 rid phase deal.Use.Random i j
    let r1 ← deal.points_of_loop0 { start := 0#usize, «end» := randoms } r s
    let i1 ← deal.solved_at geo i j
    if i1 < geo.k
    then
      let c1 ←
        deal.points_of_loop1 { start := 0#usize, «end» := covers } values pad c
          0#usize
      ok (r1, c1)
    else
      let s1 ← deal.pair_stream key1 rid phase deal.Use.Cover i j
      let c1 ← deal.points_of_loop2 { start := 0#usize, «end» := covers } c s1
      ok (r1, c1)
  else
    let (pad1, r1, «at») ←
      deal.points_of_loop3 { start := 0#usize, «end» := randoms } values pad r
        0#usize
    let i1 ← deal.solved_at geo i j
    if i1 < geo.k
    then
      let c1 ←
        deal.points_of_loop4 { start := 0#usize, «end» := covers } values pad1
          c «at»
      ok (r1, c1)
    else
      let s ← deal.pair_stream key1 rid phase deal.Use.Cover i j
      let c1 ← deal.points_of_loop5 { start := 0#usize, «end» := covers } c s
      ok (r1, c1)

/-- [gyre_helped::deal::extract]: loop body 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.extract_loop0_loop0.body
  (points : Slice (alloc.vec.Vec Std.U32)) (u : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done column)
  | some i =>
    let v ← Slice.index_usize points i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v u
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        column i
    let column1 := index_mut_back i1
    ok (cont (iter1, column1))

/-- [gyre_helped::deal::extract]: loop 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.extract_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (points : Slice (alloc.vec.Vec Std.U32)) (column : alloc.vec.Vec Std.U32)
  (u : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, column1) => deal.extract_loop0_loop0.body points u iter1
      column1)
    (iter, column)

/-- [gyre_helped::deal::extract]: loop body 2:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.extract_loop0_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (n : Std.Usize)
  (column : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some o1 =>
    let i := alloc.vec.Vec.len out
    if i < n
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U32)) v o1
      let s := alloc.vec.Vec.deref v1
      let s1 := alloc.vec.Vec.deref column
      let i1 ← pack.dot s s1
      let out1 ← alloc.vec.Vec.push out i1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre_helped::deal::extract]: loop 2:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.extract_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (column : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => deal.extract_loop0_loop1.body v n column iter1 out1)
    (iter, out)

/-- [gyre_helped::deal::extract]: loop body 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.extract_loop0.body
  (geo : pack.Geometry) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (points : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize) (rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (column : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, column))
  | some u =>
    let column1 ←
      deal.extract_loop0_loop0 { start := 0#usize, «end» := geo.m } points
        column u
    let out1 ←
      deal.extract_loop0_loop1 { start := 0#usize, «end» := rows } v n out
        column1
    ok (cont (iter1, out1, column1))

/-- [gyre_helped::deal::extract]: loop 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.extract_loop0
  (geo : pack.Geometry) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (points : Slice (alloc.vec.Vec Std.U32)) (n : Std.Usize) (rows : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (column : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1, column1) => deal.extract_loop0.body geo v points n rows
      iter1 out1 column1)
    (iter, out, column)

/-- [gyre_helped::deal::extract]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.extract
  (geo : pack.Geometry) (points : Slice (alloc.vec.Vec Std.U32))
  (dealings : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let rows ← geo.m - geo.h
  let out := alloc.vec.Vec.with_capacity Std.U32 n
  let column ← alloc.vec.from_elem core.clone.CloneU32 0#u32 geo.m
  let (out1, column1) ←
    deal.extract_loop0 geo { start := 0#usize, «end» := dealings } geo.extract
      points n rows out column
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) column1
  ok out1

/-- [gyre_helped::deal::receive]: loop body 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.receive_loop0.body
  (m : Std.Usize) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (j : Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (rid : Array Std.U8 64#usize)
  (phase : Std.U8) (incoming : Slice (alloc.vec.Vec Std.U32)) (own : deal.Own)
  (randoms : Std.Usize) (covers : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (rand_points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (cover_points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (rand_points, cover_points))
  | some i3 =>
    if i3 = j
    then
      let v7 ← alloc.vec.CloneVec.clone core.clone.CloneU32 own.randoms
      let rand_points1 ← alloc.vec.Vec.push rand_points v7
      let v8 ← alloc.vec.CloneVec.clone core.clone.CloneU32 own.covers
      let cover_points1 ← alloc.vec.Vec.push cover_points v8
      ok (cont (iter1, rand_points1, cover_points1))
    else
      let a ← Slice.index_usize keys i3
      let v7 ← Slice.index_usize incoming i3
      let s := alloc.vec.Vec.deref v7
      let (r, c) ←
        deal.points_of
          {
            m,
            h := i,
            k := i1,
            d := i2,
            to_lanes := v,
            to_points := v1,
            seeded := v2,
            fill := v3,
            solved := v4,
            cover := v5,
            extract := v6
          } (i3, j) a rid phase s (randoms, covers)
      let rand_points1 ← alloc.vec.Vec.push rand_points r
      let cover_points1 ← alloc.vec.Vec.push cover_points c
      ok (cont (iter1, rand_points1, cover_points1))

/-- [gyre_helped::deal::receive]: loop 0:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.receive_loop0
  (iter : core.ops.range.Range Std.Usize) (m : Std.Usize) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v3 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
  (v5 : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U32)) (j : Std.Usize)
  (keys : Slice (Array Std.U8 32#usize)) (rid : Array Std.U8 64#usize)
  (phase : Std.U8) (incoming : Slice (alloc.vec.Vec Std.U32)) (own : deal.Own)
  (randoms : Std.Usize) (covers : Std.Usize)
  (rand_points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (cover_points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, rand_points1, cover_points1) => deal.receive_loop0.body m i i1
      i2 v v1 v2 v3 v4 v5 v6 j keys rid phase incoming own randoms covers iter1
      rand_points1 cover_points1)
    (iter, rand_points, cover_points)

/-- [gyre_helped::deal::receive]: loop body 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.deal.receive_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (rand_points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (cover_points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U32)) × (alloc.vec.Vec (alloc.vec.Vec Std.U32))) Unit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ())
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) rand_points i
    let v1 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v
    let (v2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U32)) cover_points i
    let v3 ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) v2
    let cover_points1 := index_mut_back1 v3
    let rand_points1 := index_mut_back v1
    ok (cont (iter1, rand_points1, cover_points1))

/-- [gyre_helped::deal::receive]: loop 1:
    Source: 'gyre-helped/src/deal.rs' -/
@[rust_loop]
def _root_.gyre_helped.deal.receive_loop1
  (iter : core.ops.range.Range Std.Usize)
  (rand_points : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (cover_points : alloc.vec.Vec (alloc.vec.Vec Std.U32)) :
  Result Unit
  := do
  loop
    (fun (iter1, rand_points1, cover_points1) => deal.receive_loop1.body iter1
      rand_points1 cover_points1)
    (iter, rand_points, cover_points)

/-- [gyre_helped::deal::receive]:
    Source: 'gyre-helped/src/deal.rs' -/
def _root_.gyre_helped.deal.receive
  (geo : pack.Geometry) (j : Std.Usize) (keys : Slice (Array Std.U8 32#usize))
  (rid : Array Std.U8 64#usize) (phase : Std.U8)
  (incoming : Slice (alloc.vec.Vec Std.U32)) (own : deal.Own)
  (p : (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let (n_random, n_cover) := p
  let randoms ← deal.dealings geo n_random
  let covers ← deal.dealings geo n_cover
  let rand_points := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) geo.m
  let cover_points := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U32) geo.m
  let (rand_points1, cover_points1) ←
    deal.receive_loop0 { start := 0#usize, «end» := geo.m } geo.m geo.h 
      geo.k geo.d geo.to_lanes geo.to_points geo.seeded geo.fill geo.solved
      geo.cover geo.extract j keys rid phase incoming own randoms covers
      rand_points cover_points
  let s := alloc.vec.Vec.deref rand_points1
  let r ← deal.extract geo s randoms n_random
  let s1 := alloc.vec.Vec.deref cover_points1
  let c ← deal.extract geo s1 covers n_cover
  deal.receive_loop1 { start := 0#usize, «end» := geo.m } rand_points1
    cover_points1
  ok (r, c)

end gyre_helped
