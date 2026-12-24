-- Written by code/translate.sh from the crate frazil-robust. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilRobust.Types
import Rust.FrazilRobust.Ext
import Rust.FrazilRobust.Funs.AllocSrcVecMod
import Rust.FrazilRobust.Funs.Case
import Rust.FrazilRobust.Funs.Draw
import Rust.FrazilRobust.Funs.Holder
import Rust.FrazilRobust.Funs.Items
import Rust.FrazilRobust.Funs.Rebuild
import Rust.FrazilRobust.Funs.Rule
import Rust.FrazilRobust.Funs.Stock
import Rust.FrazilRobust.Funs.Story
import Rust.FrazilRobust.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_robust

variable [X : Ext]

/-- [frazil_robust::list::{impl core::ops::drop::Drop for frazil_robust::list::Body}::drop]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.Body.Insts.CoreOpsDropDrop.drop
  (self : list.Body) : Result list.Body := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.chain
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.accept
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.terms
  ok { self with chain := a, accept := a1, terms := v }

/-- Trait implementation: [frazil_robust::list::{impl core::ops::drop::Drop for frazil_robust::list::Body}]
    Source: 'frazil-robust/src/list.rs' -/
@[reducible]
def _root_.frazil_robust.list.Body.Insts.CoreOpsDropDrop : core.ops.drop.Drop list.Body := {
  drop := list.Body.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_robust::list::{frazil_robust::list::List}::shut]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.shut (self : list.List) : Result list.List := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.chain
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.points
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.numbers
  ok { self with held := true, chain := a, points := v, numbers := v1 }

/-- [frazil_robust::list::{impl core::ops::drop::Drop for frazil_robust::list::List}::drop]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.Insts.CoreOpsDropDrop.drop
  (self : list.List) : Result list.List := do
  list.List.shut self

/-- Trait implementation: [frazil_robust::list::{impl core::ops::drop::Drop for frazil_robust::list::List}]
    Source: 'frazil-robust/src/list.rs' -/
@[reducible]
def _root_.frazil_robust.list.List.Insts.CoreOpsDropDrop : core.ops.drop.Drop list.List := {
  drop := list.List.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_robust::list::{impl core::ops::drop::Drop for frazil_robust::list::Seeds}::drop]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.Seeds.Insts.CoreOpsDropDrop.drop
  (self : list.Seeds) : Result list.Seeds := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.points
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.own
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes) self.blinds
  let s ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.large.Six.Insts.ZeroizeDefaultIsZeroes self.own_key
  ok { points := v, own := a, blinds := v1, own_key := s }

/-- Trait implementation: [frazil_robust::list::{impl core::ops::drop::Drop for frazil_robust::list::Seeds}]
    Source: 'frazil-robust/src/list.rs' -/
@[reducible]
def _root_.frazil_robust.list.Seeds.Insts.CoreOpsDropDrop : core.ops.drop.Drop list.Seeds := {
  drop := list.Seeds.Insts.CoreOpsDropDrop.drop
}

/-- [frazil_robust::list::{frazil_robust::list::Seeds}::take]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.Seeds.take
  (self : list.Seeds) (p : frazil.profile.Profile)
  (drawn : frazil.sources.Expanded) (rank : Std.Usize)
  (t : (Std.Usize × Std.Usize × Bool)) :
  Result (Std.Usize × list.Seeds)
  := do
  let (k, «at», first) := t
  let i ← p.f + 1#usize
  let i1 ← lift (UScalar.cast_fromBool .Usize first)
  let i2 ← 1#usize + i1
  let len ← i * i2
  let i3 ← 2#usize * p.t
  let i4 ← i3 * k
  let i5 ← 2#usize * p.t
  let i6 ← k + 1#usize
  let i7 ← i5 * i6
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.k.K) drawn.k { start := i4, «end» := i7 }
  let v ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone s
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut self.own)
  let i8 ← p.t * k
  let i9 ← i8 + rank
  let i10 ← 2#usize * i9
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.k.K) drawn.own_k { start := i10 }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.k.K) s2 { «end» := 2#usize }
  let s4 ←
    core.slice.Slice.copy_from_slice seed_engine.k.K.Insts.CoreMarkerCopy s1 s3
  let i11 ← «at» + len
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.large.Six) drawn.p { start := «at», «end» := i11 }
  let v1 ←
    alloc.slice.Slice.to_vec seed_engine.large.Six.Insts.CoreCloneClone s5
  if first
  then
    if rank <= p.f
    then
      let i12 ← «at» + p.f
      let i13 ← i12 + 1#usize
      let i14 ← i13 + rank
      let s6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.large.Six) drawn.own_p i14
      let a := to_slice_mut_back s4
      ok (len, { points := v, own := a, blinds := v1, own_key := s6 })
    else
      let a := to_slice_mut_back s4
      ok (len, { self with points := v, own := a, blinds := v1 })
  else
    let a := to_slice_mut_back s4
    ok (len, { self with points := v, own := a, blinds := v1 })

/-- [frazil_robust::list::{frazil_robust::list::Seeds}::terms]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.Seeds.terms_loop.body
  (self : list.Seeds) (bit : seed_engine.k.K) (weight : seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some l =>
    let i ← 2#usize * l
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) self.points i
    let i1 ← 2#usize * l
    let i2 ← i1 + 1#usize
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) self.points i2
    let k2 ← seed_engine.k.K.times bit k1
    let k3 ← seed_engine.k.K.plus k k2
    let k4 ← seed_engine.k.K.times k3 weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) terms l
    let terms1 := index_mut_back k4
    ok (cont (iter1, terms1))

/-- [frazil_robust::list::{frazil_robust::list::Seeds}::terms]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.Seeds.terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.Seeds)
  (bit : seed_engine.k.K) (weight : seed_engine.k.K)
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.Seeds.terms_loop.body self bit weight iter1
      terms1)
    (iter, terms)

/-- [frazil_robust::list::{frazil_robust::list::Seeds}::terms]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.Seeds.terms
  (self : list.Seeds) (bit : seed_engine.k.K) (weight : seed_engine.k.K)
  (count : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let terms ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO count
  list.Seeds.terms_loop { start := 0#usize, «end» := count } self bit weight
    terms

/-- [frazil_robust::list::{frazil_robust::list::Pass}::add]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.Pass.add_loop0.body
  (all : Slice Std.Usize) (index : Std.Usize) (slot : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.Pass) list.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let i ← Slice.index_usize all l
    let block ← frazil.sources.seed index i
    let i1 ← Slice.index_usize all l
    let owner ← 1#u32 <<< i1
    let v ←
      alloc.vec.Vec.push self.over_k ({ block, slot, owner } :
        frazil.sources.Want)
    let i2 ← block + 2#usize
    let v1 ←
      alloc.vec.Vec.push v ({ block := i2, slot, owner } : frazil.sources.Want)
    ok (cont (iter1, { self with over_k := v1 }))

/-- [frazil_robust::list::{frazil_robust::list::Pass}::add]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.Pass.add_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass)
  (all : Slice Std.Usize) (index : Std.Usize) (slot : Std.Usize) :
  Result list.Pass
  := do
  loop
    (fun (iter1, self1) => list.Pass.add_loop0.body all index slot iter1 self1)
    (iter, self)

/-- [frazil_robust::list::{frazil_robust::list::Pass}::add]: loop body 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.Pass.add_loop1.body
  (all : Slice Std.Usize) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.Pass) list.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let i ← Slice.index_usize all g
    let i1 ← frazil.sources.keeper_blind index i
    let v ←
      alloc.vec.Vec.push self.over_p
        ({ block := i1, slot := 0#usize, owner := 0#u32 } :
        frazil.sources.Want)
    ok (cont (iter1, { self with over_p := v }))

/-- [frazil_robust::list::{frazil_robust::list::Pass}::add]: loop 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.Pass.add_loop1
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass)
  (all : Slice Std.Usize) (index : Std.Usize) :
  Result list.Pass
  := do
  loop
    (fun (iter1, self1) => list.Pass.add_loop1.body all index iter1 self1)
    (iter, self)

/-- [frazil_robust::list::{frazil_robust::list::Pass}::add]: loop body 2:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.Pass.add_loop2.body
  (all : Slice Std.Usize) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.Pass) list.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let i ← Slice.index_usize all g
    let block ← frazil.sources.keeper_key index i
    let i1 ← Slice.index_usize all g
    let owner ← 1#u32 <<< i1
    let v ←
      alloc.vec.Vec.push self.over_p ({ block, slot := 0#usize, owner } :
        frazil.sources.Want)
    ok (cont (iter1, { self with over_p := v }))

/-- [frazil_robust::list::{frazil_robust::list::Pass}::add]: loop 2:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.Pass.add_loop2
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass)
  (all : Slice Std.Usize) (index : Std.Usize) :
  Result list.Pass
  := do
  loop
    (fun (iter1, self1) => list.Pass.add_loop2.body all index iter1 self1)
    (iter, self)

/-- [frazil_robust::list::{frazil_robust::list::Pass}::add]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.Pass.add
  (self : list.Pass) (all : Slice Std.Usize) (keepers : Std.Usize)
  (i : Std.Usize) (p : (Std.Usize × Std.Usize)) :
  Result list.Pass
  := do
  let (index, slot) := p
  let i1 := Slice.len all
  let self1 ←
    list.Pass.add_loop0 { start := 0#usize, «end» := i1 } self all index slot
  let self2 ←
    list.Pass.add_loop1 { start := 0#usize, «end» := keepers } self1 all index
  let i2 ← if i = 0#usize
           then ok keepers
           else ok 0#usize
  let self3 ←
    list.Pass.add_loop2 { start := 0#usize, «end» := i2 } self2 all index
  let v ← alloc.vec.Vec.push self3.these i
  ok { self3 with these := v }

/-- [frazil_robust::list::{frazil_robust::list::Pass}::hand]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.Pass.hand_loop.body
  (v : alloc.vec.Vec Std.Usize) (p : frazil.profile.Profile)
  (drawn : frazil.sources.Expanded) (rank : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice list.Seeds)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice list.Seeds) ×
    Std.Usize) (Slice list.Seeds))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let (s, index_mut_back) ← Slice.index_mut_usize out i
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v k
    let (i2, s1) ← list.Seeds.take s p drawn rank (k, «at», i1 = 0#usize)
    let at1 ← «at» + i2
    let s2 := index_mut_back s1
    ok (cont (iter1, s2, at1))

/-- [frazil_robust::list::{frazil_robust::list::Pass}::hand]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.Pass.hand_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (p : frazil.profile.Profile) (drawn : frazil.sources.Expanded)
  (rank : Std.Usize) (out : Slice list.Seeds) («at» : Std.Usize) :
  Result (Slice list.Seeds)
  := do
  loop
    (fun (iter1, out1, at1) => list.Pass.hand_loop.body v p drawn rank iter1
      out1 at1)
    (iter, out, «at»)

/-- [frazil_robust::list::{frazil_robust::list::Pass}::hand]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.Pass.hand
  (self : list.Pass) (p : frazil.profile.Profile)
  (drawn : frazil.sources.Expanded) (rank : Std.Usize) (out : Slice list.Seeds)
  :
  Result (Slice list.Seeds)
  := do
  let i := alloc.vec.Vec.len self.these
  list.Pass.hand_loop { start := 0#usize, «end» := i } self.these p drawn rank
    out 0#usize

/-- [frazil_robust::list::{frazil_robust::list::Body}::ask]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.Body.ask
  (self : list.Body) (late : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.Body)
  := do
  let i := alloc.vec.Vec.len self.asked
  if i = 2#usize
  then ok (core.result.Result.Err seed_engine.Abort.Used, self)
  else
    let bytes := Array.repeat 32#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut bytes)
    let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s late
    let bytes1 := to_slice_mut_back s1
    let v ← alloc.vec.Vec.push self.asked bytes1
    ok (core.result.Result.Ok (), { self with asked := v, proved := false })

/-- [frazil_robust::list::number]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.number
  (h : holder.Holder) (pick : moulin_core.pick.Pick) (attempt : items.Attempt)
  (kit : items.Kit) :
  Result Std.U64
  := do
  let s ← lift (Array.to_slice pick.c)
  let s1 ← lift (Array.to_slice pick.cc)
  let s2 := alloc.vec.Vec.deref attempt.u
  let (_, _, s3) ← frazil.key.Share.points h.share
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U64) s3 { «end» := frazil.profile.GAMMA }
  let i ← list.form s s1 s2 s4
  seed_engine.large.add i kit.mask

/-- [frazil_robust::list::coin_wants]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.coin_wants_loop.body
  (all : Slice Std.Usize) (me : Std.Usize) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (wants : alloc.vec.Vec frazil.sources.Want) (own : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want) × Std.Usize) ((alloc.vec.Vec frazil.sources.Want) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wants, own))
  | some i =>
    let i1 ← Slice.index_usize all i
    let block ← frazil.sources.coin_key index i1
    let i2 ← Slice.index_usize all i
    let own1 ← if i2 = me
               then ok (alloc.vec.Vec.len wants)
               else ok own
    let i3 ← Slice.index_usize all i
    let i4 ← 1#u32 <<< i3
    let wants1 ←
      alloc.vec.Vec.push wants ({ block, slot := 0#usize, owner := i4 } :
        frazil.sources.Want)
    let i5 ← block + 2#usize
    let wants2 ←
      alloc.vec.Vec.push wants1
        ({ block := i5, slot := 0#usize, owner := 0#u32 } :
        frazil.sources.Want)
    let i6 ← block + 4#usize
    let wants3 ←
      alloc.vec.Vec.push wants2
        ({ block := i6, slot := 0#usize, owner := 0#u32 } :
        frazil.sources.Want)
    ok (cont (iter1, wants3, own1))

/-- [frazil_robust::list::coin_wants]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.coin_wants_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (me : Std.Usize) (index : Std.Usize)
  (wants : alloc.vec.Vec frazil.sources.Want) (own : Std.Usize) :
  Result ((alloc.vec.Vec frazil.sources.Want) × Std.Usize)
  := do
  loop
    (fun (iter1, wants1, own1) => list.coin_wants_loop.body all me index iter1
      wants1 own1)
    (iter, wants, own)

/-- [frazil_robust::list::coin_wants]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.coin_wants
  (all : Slice Std.Usize) (me : Std.Usize) (index : Std.Usize) :
  Result ((alloc.vec.Vec frazil.sources.Want) × Std.Usize)
  := do
  let «at» ← frazil.sources.coin index
  let i := Slice.len all
  let i1 ← 3#usize * i
  let i2 ← 2#usize + i1
  let wants := alloc.vec.Vec.with_capacity frazil.sources.Want i2
  let wants1 ←
    alloc.vec.Vec.push wants
      ({ block := «at», slot := 0#usize, owner := 0#u32 } :
      frazil.sources.Want)
  let i3 ← «at» + 2#usize
  let wants2 ←
    alloc.vec.Vec.push wants1 ({ block := i3, slot := 0#usize, owner := 0#u32 }
      : frazil.sources.Want)
  let i4 := Slice.len all
  list.coin_wants_loop { start := 0#usize, «end» := i4 } all me index wants2
    0#usize

/-- [frazil_robust::list::pad_k]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.pad_k_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (terms : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice seed_engine.k.K)) (mldsa.keccak.Stream × (Slice seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, terms))
  | some i =>
    let k ← Slice.index_usize terms i
    let (k1, s1) ← seed_engine.k.K.draw s
    let k2 ← seed_engine.k.K.plus k k1
    let s2 ← Slice.update terms i k2
    ok (cont (iter1, s1, s2))

/-- [frazil_robust::list::pad_k]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.pad_k_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (terms : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  loop
    (fun (iter1, s1, terms1) => list.pad_k_loop.body iter1 s1 terms1)
    (iter, s, terms)

/-- [frazil_robust::list::pad_k]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.pad_k
  (s : mldsa.keccak.Stream) (terms : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  let i := Slice.len terms
  list.pad_k_loop { start := 0#usize, «end» := i } s terms

/-- [frazil_robust::list::next_p]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.next_p
  (s : mldsa.keccak.Stream) (kind : Std.U8) :
  Result (seed_engine.large.Six × mldsa.keccak.Stream)
  := do
  if kind = story.MASK
  then
    let (i, s1) ← seed_engine.large.draw s
    let s2 ← seed_engine.large.Six.embed i
    ok (s2, s1)
  else seed_engine.large.Six.draw s

/-- [frazil_robust::list::pad_six]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.pad_six_loop.body
  (kind : Std.U8) (add : Bool) (iter : core.ops.range.Range Std.Usize)
  (s : mldsa.keccak.Stream) (terms : Slice seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Stream ×
    (Slice seed_engine.large.Six)) (mldsa.keccak.Stream × (Slice
    seed_engine.large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s, terms))
  | some i =>
    let (pad, s1) ← list.next_p s kind
    let s2 ←
      if add
      then
        do
        let s3 ← Slice.index_usize terms i
        seed_engine.large.Six.plus s3 pad
      else
        do
        let s3 ← Slice.index_usize terms i
        seed_engine.large.Six.minus s3 pad
    let s3 ← Slice.update terms i s2
    ok (cont (iter1, s1, s3))

/-- [frazil_robust::list::pad_six]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.pad_six_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (kind : Std.U8) (add : Bool) (terms : Slice seed_engine.large.Six) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.large.Six))
  := do
  loop
    (fun (iter1, s1, terms1) => list.pad_six_loop.body kind add iter1 s1
      terms1)
    (iter, s, terms)

/-- [frazil_robust::list::pad_six]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.pad_six
  (s : mldsa.keccak.Stream) (kind : Std.U8) (add : Bool)
  (terms : Slice seed_engine.large.Six) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.large.Six))
  := do
  let i := Slice.len terms
  list.pad_six_loop { start := 0#usize, «end» := i } s kind add terms

/-- [frazil_robust::list::put_k]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.put_k_loop.body
  (terms : Slice seed_engine.k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize terms i
    let out1 ← seed_engine.k.K.encode k out
    ok (cont (iter1, out1))

/-- [frazil_robust::list::put_k]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.put_k_loop
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.put_k_loop.body terms iter1 out1)
    (iter, out)

/-- [frazil_robust::list::put_k]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.put_k
  (terms : Slice seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len terms
  list.put_k_loop { start := 0#usize, «end» := i } terms out

/-- [frazil_robust::list::add_lane]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.add_lane_loop.body
  (places : Slice Std.U32) (lanes : Std.Usize) (s : Std.Usize)
  (weight : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (bundles : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bundles)
  | some t =>
    let i ← Slice.index_usize bundles t
    let i1 ← lanes * t
    let i2 ← i1 + s
    let i3 ← Slice.index_usize places i2
    let i4 ← mldsa.ring.mul weight i3
    let i5 ← mldsa.ring.add i i4
    let s1 ← Slice.update bundles t i5
    ok (cont (iter1, s1))

/-- [frazil_robust::list::add_lane]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.add_lane_loop
  (iter : core.ops.range.Range Std.Usize) (bundles : Slice Std.U32)
  (places : Slice Std.U32) (lanes : Std.Usize) (s : Std.Usize)
  (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, bundles1) => list.add_lane_loop.body places lanes s weight
      iter1 bundles1)
    (iter, bundles)

/-- [frazil_robust::list::add_lane]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.add_lane
  (bundles : Slice Std.U32) (places : Slice Std.U32)
  (p : (Std.Usize × Std.Usize)) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let (lanes, s) := p
  let i := Slice.len places
  let i1 ← i - s
  let i2 ← core.num.Usize.div_ceil i1 lanes
  list.add_lane_loop { start := 0#usize, «end» := i2 } bundles places lanes s
    weight

/-- [frazil_robust::list::put_response]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.put_response_loop.body
  (p : frazil.profile.Profile) (me : Std.Usize) (places : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (bundles : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bundles)
  | some s =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) bundles
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
    let i ← frazil.profile.Profile.lanes p
    let i1 ← frazil.view.lane_weight p s me
    let s2 ← list.add_lane s1 places (i, s) i1
    let v1 := deref_mut_back1 s2
    let bundles1 := deref_mut_back v1
    ok (cont (iter1, bundles1))

/-- [frazil_robust::list::put_response]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.put_response_loop
  (iter : core.ops.range.Range Std.Usize) (p : frazil.profile.Profile)
  (me : Std.Usize) (places : Slice Std.U32)
  (bundles : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, bundles1) => list.put_response_loop.body p me places iter1
      bundles1)
    (iter, bundles)

/-- [frazil_robust::list::put_response]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.put_response
  (p : frazil.profile.Profile) (me : Std.Usize) (places : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← frazil.profile.Profile.bundles p
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let bundles ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← frazil.profile.Profile.lanes p
  let bundles1 ←
    list.put_response_loop { start := 0#usize, «end» := i1 } p me places
      bundles
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) bundles1
  let s := alloc.vec.Vec.deref v1
  seed_engine.wire.put_values out s 23#usize

/-- [frazil_robust::list::sketch]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.sketch
  (all : story.Open) (ring : Std.Usize) (rank : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if ring = 0#usize
  then
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) all.k rank
    seed_engine.k.K.encode k (alloc.vec.Vec.new Std.U8)
  else
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) all.p rank
    seed_engine.large.Six.encode s (alloc.vec.Vec.new Std.U8)

/-- [frazil_robust::list::{frazil_robust::list::List}::show]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.show
  (self : list.List) (kind : Std.U8) (terms : alloc.vec.Vec seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let s := alloc.vec.Vec.deref terms
  ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s
  let s1 := alloc.vec.Vec.deref terms
  let out1 ← list.put_k s1 out
  let i ← lift (UScalar.cast .Usize kind)
  massert (i < 5#usize)
  let (o, index_mut_back) ← Array.index_mut_usize self.sent i
  let a := index_mut_back o
  let (o1, index_mut_back1) ← Array.index_mut_usize a i
  let a1 := index_mut_back1 { o1 with k := terms }
  ok ({ self with sent := a1 }, out1)

/-- [frazil_robust::list::{frazil_robust::list::List}::pad]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.pad_loop.body
  (h : holder.Holder) (kind : Std.U8) (position : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (d : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some o1 =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        h.layer
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let g ← holder.Holder.group h
    let i1 ← holder.Holder.me h
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let s ← story.pads a g.kid (d, kind, position) i1 i2
    let (_, terms1) ← list.pad_k s terms
    ok (cont (iter1, terms1))

/-- [frazil_robust::list::{frazil_robust::list::List}::pad]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.pad_loop
  (iter : core.ops.range.Range Std.Usize) (h : holder.Holder) (kind : Std.U8)
  (position : Std.Usize) (terms : Slice seed_engine.k.K)
  (others : alloc.vec.Vec Std.Usize) (d : Array Std.U8 64#usize) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.List.pad_loop.body h kind position others d
      iter1 terms1)
    (iter, terms)

/-- [frazil_robust::list::{frazil_robust::list::List}::pad]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.pad
  (self : list.List) (h : holder.Holder) (p : (Std.U8 × Std.Usize))
  (terms : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  let (kind, position) := p
  let i ← holder.Holder.me h
  let i1 ← 1#u32 <<< i
  let i2 ← lift (~~~ i1)
  let i3 ← lift (self.story.signers &&& i2)
  let others ← seed_engine.program.members i3
  let d ← story.Story.d self.story
  let i4 := alloc.vec.Vec.len others
  list.List.pad_loop { start := 0#usize, «end» := i4 } h kind position terms
    others d

/-- [frazil_robust::list::{frazil_robust::list::List}::weight]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.weight
  (self : list.List) (h : holder.Holder) (slot : Std.Usize) :
  Result seed_engine.k.K
  := do
  let e ← seed_engine.keys.Terms.small h.keys.terms
  let i ← holder.Holder.me h
  let i1 ← seed_engine.keys.Terms.slot h.keys.terms slot
  let i2 ← seed_engine.small.Small.lagrange_at e self.story.signers i i1
  seed_engine.k.K.embed e i2

/-- [frazil_robust::list::{frazil_robust::list::List}::start]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.start
  (h : holder.Holder) (p : (story.Story × (Array Std.U8 64#usize)))
  (t : (frazil.view.Name × (alloc.vec.Vec (frazil.view.Name ×
  frazil.view.Name)) × Std.U64)) (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let (story1, mu) := p
  let (coin, positions, born) := t
  let me ← holder.Holder.me h
  let n := alloc.vec.Vec.len positions
  let v ← seed_engine.program.members story1.signers
  let s := alloc.vec.Vec.deref v
  let (wants, own) ← list.coin_wants s me coin.index
  let (i, _) := story1.coin
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Source)
      story1.sources i
  let s2 := alloc.vec.Vec.deref wants
  let s3 ← lift (Array.to_slice (Std.Array.empty frazil.sources.Want))
  let drawn ← frazil.sources.expand h.keys s1.rid s2 s3
  let v1 := alloc.vec.Vec.with_capacity Std.U8 32#usize
  let key ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let i1 ← rule.COIN_KEY
  let b ← holder.Holder.holds h i1
  let (drawn1, key1) ←
    if b
    then
      do
      let k ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.k.K) drawn.own_k own
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) key
      let v3 ← seed_engine.k.K.encode k v2
      let key2 := deref_mut_back v3
      ok (drawn, key2)
    else ok (drawn, key)
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key1
  let s4 := alloc.vec.Vec.deref v2
  let a ← frazil.view.chain story1.first me s4
  let (v3, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault seed_engine.k.K)
      drawn1.k
  let v4 := alloc.vec.Vec.with_capacity moulin_core.pick.Pick n
  let v5 := alloc.vec.Vec.with_capacity Std.U64 n
  let v6 := alloc.vec.Vec.with_capacity list.Body n
  let a1 ← story.unsent
  let weight ←
    list.List.weight
      {
        coin,
        positions,
        held := false,
        born,
        story := story1,
        mu,
        chain := a,
        points := v3,
        picks := v4,
        numbers := v5,
        bodies := v6,
        sent := a1,
        quarrel := none,
        signed := 0#u64
      } h 0#usize
  let terms ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO 2#usize
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      v3 0#usize
  let k1 ← seed_engine.k.K.times k weight
  let k2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      v3 1#usize
  let k3 ← seed_engine.k.K.times k2 weight
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) terms 0#usize
  let terms1 := index_mut_back k1
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      seed_engine.k.K) terms1 1#usize
  let terms2 := index_mut_back1 k3
  let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut terms2)
  let s6 ←
    list.List.pad
      {
        coin,
        positions,
        held := false,
        born,
        story := story1,
        mu,
        chain := a,
        points := v3,
        picks := v4,
        numbers := v5,
        bodies := v6,
        sent := a1,
        quarrel := none,
        signed := 0#u64
      } h (story.COIN, 0#usize) s5
  let terms3 := deref_mut_back s6
  list.List.show
    {
      coin,
      positions,
      held := false,
      born,
      story := story1,
      mu,
      chain := a,
      points := v3,
      picks := v4,
      numbers := v5,
      bodies := v6,
      sent := a1,
      quarrel := none,
      signed := 0#u64
    } story.COIN terms3 out

/-- [frazil_robust::list::{frazil_robust::list::List}::released]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.released (self : list.List) : Result Std.Usize := do
  ok (alloc.vec.Vec.len self.bodies)

/-- [frazil_robust::list::{frazil_robust::list::List}::rank]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.rank
  (self : list.List) (h : holder.Holder) : Result Std.Usize := do
  let i ← holder.Holder.me h
  let i1 ← 1#u32 <<< i
  let i2 ← i1 - 1#u32
  let i3 ← lift (self.story.signers &&& i2)
  let i4 ← core.num.U32.count_ones i3
  ok (UScalar.cast .Usize i4)

/-- [frazil_robust::list::{frazil_robust::list::List}::pad_p]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.pad_p_loop.body
  (h : holder.Holder) (kind : Std.U8) (position : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (d : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.large.Six)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.large.Six)) (Slice seed_engine.large.Six))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some o1 =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        h.layer
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v i
    let g ← holder.Holder.group h
    let i1 ← holder.Holder.me h
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let s ← story.pads a g.kid (d, kind, position) i1 i2
    let i3 ← holder.Holder.me h
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let (_, terms1) ← list.pad_six s kind (i3 < i4) terms
    ok (cont (iter1, terms1))

/-- [frazil_robust::list::{frazil_robust::list::List}::pad_p]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.pad_p_loop
  (iter : core.ops.range.Range Std.Usize) (h : holder.Holder) (kind : Std.U8)
  (position : Std.Usize) (terms : Slice seed_engine.large.Six)
  (others : alloc.vec.Vec Std.Usize) (d : Array Std.U8 64#usize) :
  Result (Slice seed_engine.large.Six)
  := do
  loop
    (fun (iter1, terms1) => list.List.pad_p_loop.body h kind position others d
      iter1 terms1)
    (iter, terms)

/-- [frazil_robust::list::{frazil_robust::list::List}::pad_p]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.pad_p
  (self : list.List) (h : holder.Holder) (p : (Std.U8 × Std.Usize))
  (terms : Slice seed_engine.large.Six) :
  Result (Slice seed_engine.large.Six)
  := do
  let (kind, position) := p
  let i ← holder.Holder.me h
  let i1 ← 1#u32 <<< i
  let i2 ← lift (~~~ i1)
  let i3 ← lift (self.story.signers &&& i2)
  let others ← seed_engine.program.members i3
  let d ← story.Story.d self.story
  let i4 := alloc.vec.Vec.len others
  list.List.pad_p_loop { start := 0#usize, «end» := i4 } h kind position terms
    others d

/-- [frazil_robust::list::{frazil_robust::list::List}::seal]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.seal
  (self : list.List) (h : holder.Holder) (body : list.Body)
  (p : ((Array Std.U8 64#usize) × (Slice Std.U8))) (out : alloc.vec.Vec Std.U8)
  :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let (d, keys) := p
  let g ← holder.Holder.group h
  let i := alloc.vec.Vec.len self.bodies
  let start := alloc.vec.Vec.len out
  let s := alloc.vec.Vec.deref body.terms
  let out1 ← list.put_k s out
  let i1 ← holder.Holder.me h
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) body.places
  let s1 := alloc.vec.Vec.deref v
  let out2 ← list.put_response g.profile i1 s1 out1
  let i2 ← holder.Holder.me h
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) keys
      { start := 32#usize }
  let i3 ← 32#usize * g.profile.t
  let i4 ← start + i3
  let (s3, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) out2 { start := i4 }
  let s4 ← frazil.view.lock d i i2 s2 s3
  let out3 := index_mut_back s4
  let (s5, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) out3 { start }
  let s6 ← frazil.view.wrap d i self.chain s5
  let s7 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) keys { «end» := 32#usize }
  let a ← frazil.view.rejected self.chain s7
  let v1 ← alloc.vec.Vec.push self.bodies body
  let out4 := index_mut_back1 s6
  ok ({ self with chain := a, bodies := v1 }, out4)

/-- [frazil_robust::list::{frazil_robust::list::List}::body]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.body
  (self : list.List) (h : holder.Holder) (stock1 : stock.Stock)
  (x : list.Seeds)
  (p : ((Array seed_engine.k.K 8#usize) × (Array Std.U8 64#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let (z, d) := p
  let g ← holder.Holder.group h
  let me ← holder.Holder.me h
  let i := alloc.vec.Vec.len self.bodies
  let (n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (frazil.view.Name × frazil.view.Name)) self.positions i
  let o ← stock.Stock.attempt stock1 n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
  | some p1 =>
    let (ready, _) := p1
    let (_, n1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) self.positions i
    let o1 ← stock.Stock.kit stock1 n1
    match o1 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
    | some p2 =>
      let (kit, _) := p2
      let p3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          story.Position) self.story.positions i
      let («at», index) := p3.kit
      let (k, _) := kit
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
          self.story.numbers i
      let i2 ← frazil.profile.Profile.first_cell g.profile i1
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          k.bits i2
      let k1 ← list.embed z i3
      let bit ←
        zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          items.Source) self.story.sources «at»
      let i4 ← items.Source.slot s index
      let weight ← list.List.weight self h i4
      let (s1, _, _) ← frazil.key.Share.points h.share
      let p4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.pick.Pick) self.picks i
      let s2 ← lift (Array.to_slice p4.c)
      let s3 := alloc.vec.Vec.deref ready.data.lanes
      let places ← draw.response s1 s2 s3
      let accept := Array.repeat 32#usize 0#u8
      let k2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) bit
      let terms ← list.Seeds.terms x k2 weight g.profile.t
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut terms)
      let s5 ← list.List.pad self h (story.BODY, i) s4
      let v := alloc.vec.Vec.with_capacity Std.U8 64#usize
      let keys ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let k3 ← Array.index_usize x.own 0#usize
      let (v1, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys
      let v2 ← seed_engine.k.K.encode k3 v1
      let k4 ← Array.index_usize x.own 0#usize
      let k5 ← Array.index_usize x.own 1#usize
      let k6 ← seed_engine.k.K.plus k4 k5
      let keys1 := deref_mut_back1 v2
      let (v3, deref_mut_back2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys1
      let v4 ← seed_engine.k.K.encode k6 v3
      let keys2 := deref_mut_back2 v4
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys2
      let s6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v5 { «end» := 32#usize }
      let a ← story.tag d i me 0#u8 s6
      let s7 ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s7
      let v6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys2
      let s8 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v6 { start := 32#usize }
      let a1 ← story.tag d i me 1#u8 s8
      let s9 ← lift (Array.to_slice a1)
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s9
      let (s10, to_slice_mut_back) ← lift (Array.to_slice_mut accept)
      let v7 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys2
      let s11 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v7 { start := 32#usize }
      let s12 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s10 s11
      let a2 := to_slice_mut_back s12
      let v8 := deref_mut_back s5
      let v9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys2
      let s13 := alloc.vec.Vec.deref v9
      let (self1, out3) ←
        list.List.seal self h
          {
            chain := self.chain,
            accept := a2,
            terms := v8,
            places,
            asked := (alloc.vec.Vec.new (Array Std.U8 32#usize)),
            proved := false
          } (d, s13) out2
      ok (core.result.Result.Ok (), self1, out3)

/-- [frazil_robust::list::{frazil_robust::list::List}::guarded]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.guarded_loop.body
  (s : story.Story) (v : alloc.vec.Vec Std.U64) (seeds : Slice list.Seeds)
  (g : Std.Usize) («from» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (term : seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    seed_engine.large.Six) seed_engine.large.Six)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done term)
  | some i =>
    let i1 ← «from» + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let i3 ← «from» + i
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        s.numbers i3
    let gap ← seed_engine.large.sub i2 i4
    let s1 ← Slice.index_usize seeds i
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) s1.blinds g
    let s3 ← seed_engine.large.Six.scale s2 gap
    let term1 ← seed_engine.large.Six.plus term s3
    ok (cont (iter1, term1))

/-- [frazil_robust::list::{frazil_robust::list::List}::guarded]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.guarded_loop
  (iter : core.ops.range.Range Std.Usize) (s : story.Story)
  (v : alloc.vec.Vec Std.U64) (seeds : Slice list.Seeds) (g : Std.Usize)
  («from» : Std.Usize) (term : seed_engine.large.Six) :
  Result seed_engine.large.Six
  := do
  loop
    (fun (iter1, term1) => list.List.guarded_loop.body s v seeds g «from» iter1
      term1)
    (iter, term)

/-- [frazil_robust::list::{frazil_robust::list::List}::guarded]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.guarded
  (self : list.List) (seeds : Slice list.Seeds) (g : Std.Usize)
  (keepers : Std.Usize) :
  Result seed_engine.large.Six
  := do
  let «from» := alloc.vec.Vec.len self.bodies
  let s ← Slice.index_usize seeds 0#usize
  let i ← keepers + g
  let term ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.large.Six) s.blinds i
  let i1 := Slice.len seeds
  list.List.guarded_loop { start := 0#usize, «end» := i1 } self.story
    self.numbers seeds g «from» term

/-- [frazil_robust::list::{frazil_robust::list::List}::keepers]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.keepers_loop0.body
  (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (i1 : Std.U32) (v1 : alloc.vec.Vec items.Source)
  (p : (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec story.Position)
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec story.Step) (v5 : alloc.vec.Vec (Array Std.U8 48#usize))
  (v6 : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec seed_engine.k.K)
  (v8 : alloc.vec.Vec moulin_core.pick.Pick) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec list.Body) (a3 : Array story.Open 5#usize)
  (o : Option (story.Quarrel × story.Open)) (i2 : Std.U64)
  (seeds : Slice list.Seeds) (f : Std.Usize) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.large.Six)) (alloc.vec.Vec seed_engine.large.Six))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done terms)
  | some g =>
    let i3 ← f + 1#usize
    let s ←
      list.List.guarded
        {
          coin := n,
          positions := v,
          held := b,
          born := i,
          story :=
            {
              signers := i1,
              sources := v1,
              coin := p,
              positions := v2,
              first := a,
              shown := v3,
              steps := v4,
              hashes := v5,
              numbers := v6
            },
          mu := a1,
          chain := a2,
          points := v7,
          picks := v8,
          numbers := v9,
          bodies := v10,
          sent := a3,
          quarrel := o,
          signed := i2
        } seeds g i3
    let s1 ← seed_engine.large.Six.scale s weight
    let terms1 ← alloc.vec.Vec.push terms s1
    ok (cont (iter1, terms1))

/-- [frazil_robust::list::{frazil_robust::list::List}::keepers]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.keepers_loop0
  (iter : core.ops.range.Range Std.Usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (i1 : Std.U32) (v1 : alloc.vec.Vec items.Source)
  (p : (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec story.Position)
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec story.Step) (v5 : alloc.vec.Vec (Array Std.U8 48#usize))
  (v6 : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec seed_engine.k.K)
  (v8 : alloc.vec.Vec moulin_core.pick.Pick) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec list.Body) (a3 : Array story.Open 5#usize)
  (o : Option (story.Quarrel × story.Open)) (i2 : Std.U64)
  (seeds : Slice list.Seeds) (f : Std.Usize) (weight : Std.U64)
  (terms : alloc.vec.Vec seed_engine.large.Six) :
  Result (alloc.vec.Vec seed_engine.large.Six)
  := do
  loop
    (fun (iter1, terms1) => list.List.keepers_loop0.body n v b i i1 v1 p v2 a
      v3 v4 v5 v6 a1 a2 v7 v8 v9 v10 a3 o i2 seeds f weight iter1 terms1)
    (iter, terms)

/-- [frazil_robust::list::{frazil_robust::list::List}::keepers]: loop body 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.keepers_loop1.body
  (terms : alloc.vec.Vec seed_engine.large.Six)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) terms g
    let out1 ← seed_engine.large.Six.encode s out
    ok (cont (iter1, out1))

/-- [frazil_robust::list::{frazil_robust::list::List}::keepers]: loop 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.keepers_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (terms : alloc.vec.Vec seed_engine.large.Six) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.keepers_loop1.body terms iter1 out1)
    (iter, out)

/-- [frazil_robust::list::{frazil_robust::list::List}::keepers]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.keepers
  (self : list.List) (h : holder.Holder) (seeds : Slice list.Seeds)
  (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let g ← holder.Holder.group h
  let i ← holder.Holder.me h
  let weight ← seed_engine.large.lagrange self.story.signers i
  let i1 ← g.profile.f + 1#usize
  let terms := alloc.vec.Vec.with_capacity seed_engine.large.Six i1
  let i2 ← g.profile.f + 1#usize
  let terms1 ←
    list.List.keepers_loop0 { start := 0#usize, «end» := i2 } self.coin
      self.positions self.held self.born self.story.signers self.story.sources
      self.story.coin self.story.positions self.story.first self.story.shown
      self.story.steps self.story.hashes self.story.numbers self.mu self.chain
      self.points self.picks self.numbers self.bodies self.sent self.quarrel
      self.signed seeds g.profile.f weight terms
  let i3 := alloc.vec.Vec.len self.bodies
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut terms1)
  let s1 ← list.List.pad_p self h (story.KEEPERS, i3) s
  let terms2 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref terms2
  ct.open_slice seed_engine.large.Six.Insts.CoreMarkerCopy s2
  let i4 := alloc.vec.Vec.len terms2
  let out1 ←
    list.List.keepers_loop1 { start := 0#usize, «end» := i4 } out terms2
  let i5 ← lift (UScalar.cast .Usize story.KEEPERS)
  let (o, index_mut_back) ← Array.index_mut_usize self.sent i5
  let s3 := alloc.vec.Vec.deref terms2
  let v ←
    alloc.vec.Vec.extend_from_slice seed_engine.large.Six.Insts.CoreCloneClone
      o.p s3
  let a := index_mut_back { o with p := v }
  let i6 ← list.List.rank { self with sent := a } h
  if i6 <= g.profile.f
  then
    let v1 := alloc.vec.Vec.with_capacity Std.U8 64#usize
    let key ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let i7 ← rule.KEEPER_KEY
    let b ← holder.Holder.holds h i7
    let key1 ←
      if b
      then
        do
        let s4 ← Slice.index_usize seeds 0#usize
        let (v2, deref_mut_back1) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key
        let v3 ← seed_engine.large.Six.encode s4.own_key v2
        ok (deref_mut_back1 v3)
      else ok key
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key1
    let s4 := alloc.vec.Vec.deref v2
    let a1 ← frazil.view.kept self.chain s4
    ok ({ self with chain := a1, sent := a }, out1)
  else ok ({ self with sent := a }, out1)

/-- [frazil_robust::list::{frazil_robust::list::List}::release]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.release_loop.body
  (s : frazil.key.Share) (t : seed_engine.keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : seed_engine.keys.Tag) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (o1 : Option seed_engine.sealed.Hedge)
  (s1 : seed_engine.firm.claims.Signer) (r : seed_engine.firm.claims.Roster)
  (c : seed_engine.firm.crew.Crew)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable) (p : (Std.U64 × Std.U64))
  (stock1 : stock.Stock) (seeds : Slice list.Seeds) (d : Array Std.U8 64#usize)
  (z1 : Array seed_engine.k.K 8#usize) (iter : core.ops.range.Range Std.Usize)
  (self : list.List) (out : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.List ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit seed_engine.Abort))
    ((core.result.Result Unit seed_engine.Abort) × list.List × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (result, self, out))
  | some i1 =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let s2 ← Slice.index_usize seeds i1
      let (result1, self1, out1) ←
        list.List.body self
          {
            share := s,
            keys :=
              {
                terms := t,
                me := i,
                «name» := a,
                pairs := v,
                sets := v1,
                seeds := v2,
                crews := v3,
                covers := v4,
                tag := t1,
                origin := o,
                salt := a1,
                «seal» := o1
              },
            signer := s1,
            roster := r,
            crew := c,
            layer := z,
            table := ot,
            without := p
          } stock1 s2 (z1, d) out
      ok (cont (iter1, self1, out1, result1))
    else ok (cont (iter1, self, out, result))

/-- [frazil_robust::list::{frazil_robust::list::List}::release]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.release_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (s : frazil.key.Share) (t : seed_engine.keys.Terms) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (v1 : alloc.vec.Vec Std.U32) (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec Std.U32) (v4 : alloc.vec.Vec (Array Std.U8 32#usize))
  (t1 : seed_engine.keys.Tag) (o : seed_engine.keys.Origin)
  (a1 : Array Std.U8 64#usize) (o1 : Option seed_engine.sealed.Hedge)
  (s1 : seed_engine.firm.claims.Signer) (r : seed_engine.firm.claims.Roster)
  (c : seed_engine.firm.crew.Crew)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable) (p : (Std.U64 × Std.U64))
  (stock1 : stock.Stock) (seeds : Slice list.Seeds)
  (out : alloc.vec.Vec Std.U8) (d : Array Std.U8 64#usize)
  (z1 : Array seed_engine.k.K 8#usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1, result1) => list.List.release_loop.body s t i a v
      v1 v2 v3 v4 t1 o a1 o1 s1 r c z ot p stock1 seeds d z1 iter1 self1 out1
      result1)
    (iter, self, out, result)

/-- [frazil_robust::list::{frazil_robust::list::List}::release]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.release
  (self : list.List) (h : holder.Holder) (stock1 : stock.Stock)
  (seeds : Slice list.Seeds) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let d ← story.Story.d self.story
  let (self1, out1) ← list.List.keepers self h seeds out
  let i := alloc.vec.Vec.len self1.bodies
  let i1 ← holder.Holder.me h
  let s ← lift (Array.to_slice self1.chain)
  let a ← story.tag d i i1 story.CHAIN s
  let s1 ← lift (Array.to_slice a)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let s2 ← seed_engine.keys.Terms.small h.keys.terms
  let z ← seed_engine.k.K.powers s2
  let i2 := Slice.len seeds
  list.List.release_loop { start := 0#usize, «end» := i2 } self1 h.share
    h.keys.terms h.keys.me h.keys.name h.keys.pairs h.keys.sets h.keys.seeds
    h.keys.crews h.keys.covers h.keys.tag h.keys.origin h.keys.salt h.keys.seal
    h.signer h.roster h.crew h.layer h.table h.without stock1 seeds out2 d z
    (core.result.Result.Ok ())

/-- [frazil_robust::list::{frazil_robust::list::List}::pass]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.pass_loop.body
  (v : alloc.vec.Vec story.Position) (b : Std.Usize)
  (p : frazil.profile.Profile) («from» : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (source : items.Source)
  (iter : core.ops.range.Range Std.Usize) (pass : list.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.Pass)
    (frazil.profile.Profile × list.Pass))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, pass))
  | some i =>
    let i1 ← «from» + i
    let p1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        story.Position) v i1
    let («at», index) := p1.kit
    if «at» = b
    then
      let s := alloc.vec.Vec.deref all
      let i2 ← p.f + 1#usize
      let i3 ← items.Source.slot source index
      let pass1 ← list.Pass.add pass s i2 i (index, i3)
      ok (cont (iter1, pass1))
    else ok (cont (iter1, pass))

/-- [frazil_robust::list::{frazil_robust::list::List}::pass]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.pass_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec story.Position)
  (b : Std.Usize) (p : frazil.profile.Profile) («from» : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (source : items.Source) (pass : list.Pass) :
  Result (frazil.profile.Profile × list.Pass)
  := do
  loop
    (fun (iter1, pass1) => list.List.pass_loop.body v b p «from» all source
      iter1 pass1)
    (iter, pass)

/-- [frazil_robust::list::{frazil_robust::list::List}::pass]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.pass
  (self : list.List) (h : holder.Holder) (b : Std.Usize)
  (out : Slice list.Seeds) :
  Result (Slice list.Seeds)
  := do
  let g ← holder.Holder.group h
  let «from» := alloc.vec.Vec.len self.bodies
  let all ← seed_engine.program.members self.story.signers
  let source ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice items.Source)
      self.story.sources b
  let i := Slice.len out
  let (p, pass) ←
    list.List.pass_loop { start := 0#usize, «end» := i } self.story.positions b
      g.profile «from» all source
      {
        over_k := (alloc.vec.Vec.new frazil.sources.Want),
        over_p := (alloc.vec.Vec.new frazil.sources.Want),
        these := (alloc.vec.Vec.new Std.Usize)
      }
  let b1 ← alloc.vec.Vec.is_empty Global pass.these
  if b1
  then ok out
  else
    let s := alloc.vec.Vec.deref pass.over_k
    let s1 := alloc.vec.Vec.deref pass.over_p
    let drawn ← frazil.sources.expand h.keys source.rid s s1
    let i1 ← list.List.rank self h
    list.Pass.hand pass p drawn i1 out

/-- [frazil_robust::list::{frazil_robust::list::List}::holds]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.holds_loop.body
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (stock1 : stock.Stock) (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) v i
    let o1 ← stock.Stock.attempt stock1 n
    let b := core.option.Option.is_some o1
    let b1 : Bool ←
      if b
      then
        do
        let (_, n1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (frazil.view.Name × frazil.view.Name)) v i
        let o2 ← stock.Stock.kit stock1 n1
        ok (core.option.Option.is_some o2)
      else ok false
    ok (cont (iter1, out && b1))

/-- [frazil_robust::list::{frazil_robust::list::List}::holds]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.holds_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name))
  (stock1 : stock.Stock) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => list.List.holds_loop.body v stock1 iter1 out1)
    (iter, out)

/-- [frazil_robust::list::{frazil_robust::list::List}::holds]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.holds
  (self : list.List) (stock1 : stock.Stock) (count : Std.Usize) :
  Result Bool
  := do
  let «from» := alloc.vec.Vec.len self.bodies
  let i ← «from» + count
  list.List.holds_loop { start := «from», «end» := i } self.positions stock1
    true

/-- [frazil_robust::list::{frazil_robust::list::List}::seeds]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.seeds_loop0.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec list.Seeds) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.Seeds)) (alloc.vec.Vec list.Seeds))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let a := Array.repeat 2#usize seed_engine.k.K.ZERO
    let a1 := Array.repeat 6#usize 0#u64
    let out1 ←
      alloc.vec.Vec.push out
        ({
           points := (alloc.vec.Vec.new seed_engine.k.K),
           own := a,
           blinds := (alloc.vec.Vec.new seed_engine.large.Six),
           own_key := a1
         } : list.Seeds)
    ok (cont (iter1, out1))

/-- [frazil_robust::list::{frazil_robust::list::List}::seeds]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec list.Seeds) :
  Result (alloc.vec.Vec list.Seeds)
  := do
  loop
    (fun (iter1, out1) => list.List.seeds_loop0.body iter1 out1)
    (iter, out)

/-- [frazil_robust::list::{frazil_robust::list::List}::seeds]: loop body 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.seeds_loop1.body
  (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (i1 : Std.U32) (v1 : alloc.vec.Vec items.Source)
  (p : (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec story.Position)
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec story.Step) (v5 : alloc.vec.Vec (Array Std.U8 48#usize))
  (v6 : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec seed_engine.k.K)
  (v8 : alloc.vec.Vec moulin_core.pick.Pick) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec list.Body) (a3 : Array story.Open 5#usize)
  (o : Option (story.Quarrel × story.Open)) (i2 : Std.U64) (h : holder.Holder)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec list.Seeds) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.Seeds)) (alloc.vec.Vec list.Seeds))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some b1 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ←
      list.List.pass
        {
          coin := n,
          positions := v,
          held := b,
          born := i,
          story :=
            {
              signers := i1,
              sources := v1,
              coin := p,
              positions := v2,
              first := a,
              shown := v3,
              steps := v4,
              hashes := v5,
              numbers := v6
            },
          mu := a1,
          chain := a2,
          points := v7,
          picks := v8,
          numbers := v9,
          bodies := v10,
          sent := a3,
          quarrel := o,
          signed := i2
        } h b1 s
    let out1 := deref_mut_back s1
    ok (cont (iter1, out1))

/-- [frazil_robust::list::{frazil_robust::list::List}::seeds]: loop 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.seeds_loop1
  (iter : core.ops.range.Range Std.Usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (i1 : Std.U32) (v1 : alloc.vec.Vec items.Source)
  (p : (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec story.Position)
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec story.Step) (v5 : alloc.vec.Vec (Array Std.U8 48#usize))
  (v6 : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec seed_engine.k.K)
  (v8 : alloc.vec.Vec moulin_core.pick.Pick) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec list.Body) (a3 : Array story.Open 5#usize)
  (o : Option (story.Quarrel × story.Open)) (i2 : Std.U64) (h : holder.Holder)
  (out : alloc.vec.Vec list.Seeds) :
  Result (alloc.vec.Vec list.Seeds)
  := do
  loop
    (fun (iter1, out1) => list.List.seeds_loop1.body n v b i i1 v1 p v2 a v3 v4
      v5 v6 a1 a2 v7 v8 v9 v10 a3 o i2 h iter1 out1)
    (iter, out)

/-- [frazil_robust::list::{frazil_robust::list::List}::seeds]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.seeds
  (self : list.List) (h : holder.Holder) (stock1 : stock.Stock)
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec list.Seeds) seed_engine.Abort)
  := do
  let b ← list.List.holds self stock1 count
  if b
  then
    let out := alloc.vec.Vec.with_capacity list.Seeds count
    let out1 ← list.List.seeds_loop0 { start := 0#usize, «end» := count } out
    let i := alloc.vec.Vec.len self.story.sources
    let out2 ←
      list.List.seeds_loop1 { start := 0#usize, «end» := i } self.coin
        self.positions self.held self.born self.story.signers
        self.story.sources self.story.coin self.story.positions
        self.story.first self.story.shown self.story.steps self.story.hashes
        self.story.numbers self.mu self.chain self.points self.picks
        self.numbers self.bodies self.sent self.quarrel self.signed h out1
    ok (core.result.Result.Ok out2)
  else ok (core.result.Result.Err seed_engine.Abort.Used)

/-- [frazil_robust::list::{frazil_robust::list::List}::keys]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.keys_loop.body
  (x : alloc.vec.Vec seed_engine.k.K) (weight : seed_engine.k.K)
  (gap : zeroize.Zeroizing (Array seed_engine.k.K 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some l =>
    let i ← 3#usize * l
    let i1 ← 2#usize + i
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) x i1
    let i2 ← 3#usize * l
    let i3 ← 3#usize + i2
    let i4 ← 3#usize * l
    let i5 ← 5#usize + i4
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) x { start := i3, «end» := i5 }
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 2#usize (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) gap
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice seed_engine.k.K)) a ()
    let k1 ← seed_engine.k.K.dot s s1
    let k2 ← seed_engine.k.K.plus k k1
    let k3 ← seed_engine.k.K.times k2 weight
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) terms l
    let terms1 := index_mut_back k3
    ok (cont (iter1, terms1))

/-- [frazil_robust::list::{frazil_robust::list::List}::keys]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.keys_loop
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec seed_engine.k.K)
  (weight : seed_engine.k.K)
  (gap : zeroize.Zeroizing (Array seed_engine.k.K 2#usize))
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.List.keys_loop.body x weight gap iter1 terms1)
    (iter, terms)

/-- [frazil_robust::list::{frazil_robust::list::List}::keys]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.keys
  (self : list.List) (h : holder.Holder) (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let weight ← list.List.weight self h 0#usize
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      self.points 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.story.shown { «end» := 32#usize }
  let k1 ← seed_engine.k.K.decode s
  let k2 ← seed_engine.k.K.plus k k1
  let k3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      self.points 1#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      self.story.shown { start := 32#usize }
  let k4 ← seed_engine.k.K.decode s1
  let k5 ← seed_engine.k.K.plus k3 k4
  let gap ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 2#usize [ k2, k5 ])
  let g ← holder.Holder.group h
  let terms ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO g.profile.t
  let i := alloc.vec.Vec.len terms
  let terms1 ←
    list.List.keys_loop { start := 0#usize, «end» := i } self.points weight gap
      terms
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut terms1)
  let s3 ← list.List.pad self h (story.KEYS, 0#usize) s2
  let terms2 := deref_mut_back s3
  list.List.show self story.KEYS terms2 out

/-- [frazil_robust::list::{frazil_robust::list::List}::mask]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.mask
  (self : list.List) (h : holder.Holder) (weight : Std.U64) (i : Std.Usize) :
  Result Std.U64
  := do
  let i1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.numbers i
  let i2 ← seed_engine.large.mul weight i1
  let s ← seed_engine.large.Six.embed i2
  let (s1, to_slice_mut_back) ←
    lift (Array.to_slice_mut (Array.make 1#usize [ s ]))
  let s2 ← list.List.pad_p self h (story.MASK, i) s1
  let x := to_slice_mut_back s2
  let s3 ← Array.index_usize x 0#usize
  let i3 ← Array.index_usize s3 0#usize
  ct.open core.marker.CopyU64 i3

/-- [frazil_robust::list::{frazil_robust::list::List}::masks]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.masks_loop.body
  (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (i1 : Std.U32) (v1 : alloc.vec.Vec items.Source)
  (p : (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec story.Position)
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec story.Step) (v5 : alloc.vec.Vec (Array Std.U8 48#usize))
  (v6 : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec seed_engine.k.K)
  (v8 : alloc.vec.Vec moulin_core.pick.Pick) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec list.Body) (o : Option (story.Quarrel × story.Open))
  (i2 : Std.U64) (h : holder.Holder) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a3 : Array story.Open 5#usize)
  (stock1 : stock.Stock) (terms : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array story.Open
    5#usize) × stock.Stock × (alloc.vec.Vec Std.U64)) ((Array story.Open
    5#usize) × stock.Stock × (alloc.vec.Vec Std.U64)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (a3, stock1, terms))
  | some i3 =>
    let (_, n1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) v i3
    let stock2 ← stock.Stock.mark_kit stock1 n1 (some stock.Mark.Masked)
    let term ←
      list.List.mask
        {
          coin := n,
          positions := v,
          held := b,
          born := i,
          story :=
            {
              signers := i1,
              sources := v1,
              coin := p,
              positions := v2,
              first := a,
              shown := v3,
              steps := v4,
              hashes := v5,
              numbers := v6
            },
          mu := a1,
          chain := a2,
          points := v7,
          picks := v8,
          numbers := v9,
          bodies := v10,
          sent := a3,
          quarrel := o,
          signed := i2
        } h weight i3
    let terms1 ← alloc.vec.Vec.push terms term
    let i4 ← lift (UScalar.cast .Usize story.MASK)
    let (o2, index_mut_back) ← Array.index_mut_usize a3 i4
    let s ← seed_engine.large.Six.embed term
    let v11 ← alloc.vec.Vec.push o2.p s
    let a4 := index_mut_back { o2 with p := v11 }
    ok (cont (iter1, a4, stock2, terms1))

/-- [frazil_robust::list::{frazil_robust::list::List}::masks]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.masks_loop
  (iter : core.ops.range.Range Std.Usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (i1 : Std.U32) (v1 : alloc.vec.Vec items.Source)
  (p : (Std.Usize × Std.Usize)) (v2 : alloc.vec.Vec story.Position)
  (a : Array Std.U8 64#usize) (v3 : alloc.vec.Vec Std.U8)
  (v4 : alloc.vec.Vec story.Step) (v5 : alloc.vec.Vec (Array Std.U8 48#usize))
  (v6 : alloc.vec.Vec Std.U64) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v7 : alloc.vec.Vec seed_engine.k.K)
  (v8 : alloc.vec.Vec moulin_core.pick.Pick) (v9 : alloc.vec.Vec Std.U64)
  (v10 : alloc.vec.Vec list.Body) (a3 : Array story.Open 5#usize)
  (o : Option (story.Quarrel × story.Open)) (i2 : Std.U64) (h : holder.Holder)
  (stock1 : stock.Stock) (weight : Std.U64) (terms : alloc.vec.Vec Std.U64) :
  Result ((Array story.Open 5#usize) × stock.Stock × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, a4, stock2, terms1) => list.List.masks_loop.body n v b i i1 v1
      p v2 a v3 v4 v5 v6 a1 a2 v7 v8 v9 v10 o i2 h weight iter1 a4 stock2
      terms1)
    (iter, a3, stock1, terms)

/-- [frazil_robust::list::{frazil_robust::list::List}::masks]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.masks
  (self : list.List) (h : holder.Holder) (stock1 : stock.Stock)
  («from» : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (list.List × stock.Stock × (alloc.vec.Vec Std.U8))
  := do
  let i ← holder.Holder.me h
  let weight ← seed_engine.large.lagrange self.story.signers i
  let i1 := alloc.vec.Vec.len self.picks
  let i2 ← i1 - «from»
  let terms := alloc.vec.Vec.with_capacity Std.U64 i2
  let i3 := alloc.vec.Vec.len self.picks
  let (a, stock2, terms1) ←
    list.List.masks_loop { start := «from», «end» := i3 } self.coin
      self.positions self.held self.born self.story.signers self.story.sources
      self.story.coin self.story.positions self.story.first self.story.shown
      self.story.steps self.story.hashes self.story.numbers self.mu self.chain
      self.points self.picks self.numbers self.bodies self.sent self.quarrel
      self.signed h stock1 weight terms
  let s := alloc.vec.Vec.deref terms1
  let out1 ← seed_engine.wire.put_wide out s 49#usize
  ok ({ self with sent := a }, stock2, out1)

/-- [frazil_robust::list::{frazil_robust::list::List}::note]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.note_loop.body
  (v : alloc.vec.Vec moulin_core.pick.Pick)
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U8 48#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 48#usize))) (alloc.vec.Vec (Array Std.U8 48#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pick.Pick) v i
    let v2 ← alloc.vec.Vec.push v1 p.ctilde
    ok (cont (iter1, v2))

/-- [frazil_robust::list::{frazil_robust::list::List}::note]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.note_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 48#usize))
  (v1 : alloc.vec.Vec moulin_core.pick.Pick) :
  Result (alloc.vec.Vec (Array Std.U8 48#usize))
  := do
  loop
    (fun (iter1, v2) => list.List.note_loop.body v1 iter1 v2)
    (iter, v)

/-- [frazil_robust::list::{frazil_robust::list::List}::note]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.note
  (self : list.List) (count : Std.Usize) (challenges : Slice Std.U8)
  (reply : Slice Std.U8) (told : Slice Std.U64) :
  Result list.List
  := do
  let a ← story.Story.d self.story
  let d ← frazil.view.step a count challenges reply
  let i := Slice.len told
  let v ←
    alloc.vec.Vec.push self.story.steps ({ d, masked := count, released := i }
      : story.Step)
  let i1 := alloc.vec.Vec.len self.picks
  let i2 ← i1 - count
  let i3 := alloc.vec.Vec.len self.picks
  let v1 ←
    list.List.note_loop { start := i2, «end» := i3 } self.story.hashes
      self.picks
  let v2 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU64 self.story.numbers told
  ok
    {
      self
        with
        story := { self.story with steps := v, hashes := v1, numbers := v2 }
    }

/-- [frazil_robust::list::{frazil_robust::list::List}::pick_at]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.pick_at
  (self : list.List) (h : holder.Holder) (stock1 : stock.Stock) (i : Std.Usize)
  («to» : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let (n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (frazil.view.Name × frazil.view.Name)) self.positions i
  let o ← stock.Stock.attempt stock1 n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, «to»)
  | some p =>
    let (ready, _) := p
    let (_, n1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (frazil.view.Name × frazil.view.Name)) self.positions i
    let o1 ← stock.Stock.kit stock1 n1
    match o1 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, «to»)
    | some p1 =>
      let (kit, _) := p1
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
          self.story.shown ()
      let g ← holder.Holder.group h
      let s1 := alloc.vec.Vec.deref ready.w
      let o2 ←
        frazil.view.picked (g, h.table) (self.mu, s, self.story.first) i s1
      match o2 with
      | none => ok (core.result.Result.Err seed_engine.Abort.Test, self, «to»)
      | some picked =>
        let (k, _) := kit
        let i1 ← list.number h picked.pick ready.data k
        let v ← alloc.vec.Vec.push self.numbers i1
        let to1 ← frazil.view.challenge picked.pick «to»
        let v1 ← alloc.vec.Vec.push self.picks picked.pick
        ok (core.result.Result.Ok (), { self with picks := v1, numbers := v },
          to1)

/-- [frazil_robust::list::{frazil_robust::list::List}::pick]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.pick_loop.body
  (h : holder.Holder) (stock1 : stock.Stock)
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (challenges : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.List ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit seed_engine.Abort))
    (list.List × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, challenges, result))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (result1, self1, challenges1) ←
        list.List.pick_at self h stock1 i challenges
      ok (cont (iter1, self1, challenges1, result1))
    else ok (cont (iter1, self, challenges, result))

/-- [frazil_robust::list::{frazil_robust::list::List}::pick]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.pick_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (h : holder.Holder) (stock1 : stock.Stock)
  (challenges : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (list.List × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, self1, challenges1, result1) => list.List.pick_loop.body h
      stock1 iter1 self1 challenges1 result1)
    (iter, self, challenges, result)

/-- [frazil_robust::list::{frazil_robust::list::List}::pick]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.pick
  (self : list.List) (h : holder.Holder) (stock1 : stock.Stock)
  (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    list.List)
  := do
  let «from» := alloc.vec.Vec.len self.picks
  let i ← 52#usize * count
  let challenges := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← «from» + count
  let (self1, challenges1, result) ←
    list.List.pick_loop { start := «from», «end» := i1 } self h stock1
      challenges (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok challenges1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r, self1)

/-- [frazil_robust::list::{frazil_robust::list::List}::told]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.told
  (self : list.List) (count : Std.Usize) (reply : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) seed_engine.Abort)
  := do
  let «from» := alloc.vec.Vec.len self.picks
  let sent := alloc.vec.Vec.len self.bodies
  let first ← alloc.vec.Vec.is_empty Global self.story.steps
  let expected ←
    if first
    then ok 64#usize
    else do
         let i ← «from» - sent
         seed_engine.wire.bytes i 49#usize
  let i := Slice.len reply
  if i != expected
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let i1 ← «from» + count
    let i2 := alloc.vec.Vec.len self.positions
    if i1 > i2
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i3 ← count + «from»
      let i4 ← i3 - sent
      if i4 = 0#usize
      then ok (core.result.Result.Err seed_engine.Abort.Malformed)
      else
        if first
        then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U64))
        else let i5 ← «from» - sent
             seed_engine.large.take reply i5

/-- [frazil_robust::list::{frazil_robust::list::List}::step]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.step
  (self : list.List) (h : holder.Holder) (stock1 : stock.Stock)
  (count : Std.Usize) (reply : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List × stock.Stock
    × (alloc.vec.Vec Std.U8))
  := do
  let g ← holder.Holder.group h
  let «from» := alloc.vec.Vec.len self.picks
  let sent := alloc.vec.Vec.len self.bodies
  let r ← list.List.told self count reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global self.story.steps
    let v ←
      if b
      then alloc.slice.Slice.to_vec core.clone.CloneU8 reply
      else ok self.story.shown
    let (r1, self1) ←
      list.List.pick { self with story := { self.story with shown := v } } h
        stock1 count
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := alloc.vec.Vec.len val
      let r2 ← list.List.seeds self1 h stock1 i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref val1
        let s1 := alloc.vec.Vec.deref val
        let self2 ← list.List.note self1 count s reply s1
        let i1 ← 69#usize * g.profile.t
        let i2 := alloc.vec.Vec.len val
        let i3 ← frazil.view.body_bytes g.profile
        let i4 ← i3 + 32#usize
        let i5 ← i2 * i4
        let i6 ← i1 + i5
        let i7 ← 7#usize * count
        let i8 ← i6 + i7
        let i9 ← i8 + 80#usize
        let out1 ← alloc.vec.Vec.reserve Global out i9
        let (self3, out2) ←
          if sent = 0#usize
          then
            do
            let b1 ← alloc.vec.Vec.is_empty Global val
            if b1
            then ok (self2, out1)
            else list.List.keys self2 h out1
          else ok (self2, out1)
        let b1 ← alloc.vec.Vec.is_empty Global val
        if b1
        then
          let (self4, stock2, out3) ←
            list.List.masks self3 h stock1 «from» out2
          ok (core.result.Result.Ok (), self4, stock2, out3)
        else
          let s2 := alloc.vec.Vec.deref val2
          let (r3, self4, out3) ← list.List.release self3 h stock1 s2 out2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (self5, stock2, out4) ←
              list.List.masks self4 h stock1 «from» out3
            ok (core.result.Result.Ok (), self5, stock2, out4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame seed_engine.Abort) residual
            ok (r4, self4, stock1, out3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r3, self1, stock1, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame seed_engine.Abort) residual
      ok (r2, self1, stock1, out)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, stock1, out)

/-- [frazil_robust::list::{frazil_robust::list::List}::accepts]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.accepts
  (self : list.List) (position : Std.Usize) (key : Slice Std.U8) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.bodies
  if position < i
  then
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body)
        self.bodies position
    let s ← lift (Array.to_slice b.accept)
    let b1 ← seed_engine.hash.same s key
    ct.open core.core.marker.CopyBool b1
  else ok false

/-- [frazil_robust::list::{frazil_robust::list::List}::sums]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.sums
  (self : list.List) (h : holder.Holder) (d : Array Std.U8 64#usize)
  (position : Std.Usize) (late : Slice Std.U8) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  let g ← holder.Holder.group h
  let weights ← story.bundle_weights g d position late
  let g1 ← holder.Holder.group h
  let s := alloc.vec.Vec.deref weights
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body)
      self.bodies position
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) b.places
  let s1 := alloc.vec.Vec.deref v
  let sums ← story.lane_sums g1 s s1
  let s2 := alloc.vec.Vec.deref sums
  ct.open_slice seed_engine.fq.F.Insts.CoreMarkerCopy s2
  ok sums

/-- [frazil_robust::list::{frazil_robust::list::List}::lanes]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.lanes_loop.body
  (sums : alloc.vec.Vec seed_engine.fq.F)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.fq.F) sums s
    let out1 ← seed_engine.wire.put_f out f
    ok (cont (iter1, out1))

/-- [frazil_robust::list::{frazil_robust::list::List}::lanes]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.lanes_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec seed_engine.fq.F) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.lanes_loop.body sums iter1 out1)
    (iter, out)

/-- [frazil_robust::list::{frazil_robust::list::List}::lanes]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.lanes
  (self : list.List) (h : holder.Holder) (position : Std.Usize)
  (late : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    list.List)
  := do
  let o ← story.Story.sent_under self.story position
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some d =>
    let (b, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice list.Body)
        self.bodies position
    let (r, b1) ← list.Body.ask b late
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v := index_mut_back b1
      let sums ← list.List.sums { self with bodies := v } h d position late
      let i := alloc.vec.Vec.len sums
      let out ←
        list.List.lanes_loop { start := 0#usize, «end» := i } sums
          (alloc.vec.Vec.new Std.U8)
      ok (core.result.Result.Ok out, { self with bodies := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      let v := index_mut_back b1
      ok (r1, { self with bodies := v })

/-- [frazil_robust::list::{frazil_robust::list::List}::places]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.places
  (self : list.List) (position : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U8 3680#usize
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body)
      self.bodies position
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) b.places
  let s := alloc.vec.Vec.deref v
  ct.open_slice core.marker.CopyU32 s
  let b1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body)
      self.bodies position
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) b1.places
  let s1 := alloc.vec.Vec.deref v1
  seed_engine.wire.put_values out s1 23#usize

/-- [frazil_robust::list::{frazil_robust::list::List}::account]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.account
  (self : list.List) (h : holder.Holder) (position : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    list.List × holder.Holder)
  := do
  let i := alloc.vec.Vec.len self.bodies
  if position >= i
  then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body)
        self.bodies position
    let b1 ← alloc.vec.Vec.is_empty Global b.asked
    if b1
    then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
    else
      let o ← story.Story.sent_under self.story position
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
      | some d =>
        let b2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body)
            self.bodies position
        if b2.proved
        then ok (core.result.Result.Err seed_engine.Abort.Used, self, h)
        else
          let b3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              list.Body) self.bodies position
          let b4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              list.Body) self.bodies position
          let i1 := alloc.vec.Vec.len b4.asked
          let i2 ← i1 - 1#usize
          let late ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U8 32#usize)) b3.asked i2
          let s ← lift (Array.to_slice late)
          let sums ← list.List.sums self h d position s
          let g ← holder.Holder.group h
          let i3 ← holder.Holder.me h
          let s1 ← lift (Array.to_slice late)
          let s2 := alloc.vec.Vec.deref sums
          let r ← case.lanes (g, h.keys.terms, i3) self.story (position, s1) s2
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (case1, shadow) := val
            let (b5, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                list.Body) self.bodies position
            let s3 := alloc.vec.Vec.deref case1
            let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let (r1, h1) ← case.prove h (s3, s4) shadow none
            let v := index_mut_back { b5 with proved := true }
            ok (r1, { self with bodies := v }, h1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self, h)

/-- [frazil_robust::list::{frazil_robust::list::List}::open_bunch]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.open_bunch
  (self : list.List) (b : story.Bunch) («at» : Std.Usize) (out : story.Open) :
  Result story.Open
  := do
  if b.kind = story.BODY
  then
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Body)
        self.bodies b.position
    let s := alloc.vec.Vec.deref b1.terms
    let v ←
      alloc.vec.Vec.extend_from_slice seed_engine.k.K.Insts.CoreCloneClone
        out.k s
    ok { out with k := v }
  else
    let i ← lift (UScalar.cast .Usize b.kind)
    let o ← Array.index_usize self.sent i
    story.Open.add out o b «at»

/-- [frazil_robust::list::{frazil_robust::list::List}::open]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.open_loop.body
  (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (s : story.Story) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec seed_engine.k.K)
  (v2 : alloc.vec.Vec moulin_core.pick.Pick) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec list.Body) (a2 : Array story.Open 5#usize)
  (o : Option (story.Quarrel × story.Open)) (i1 : Std.U64)
  (bunches : alloc.vec.Vec story.Bunch) (iter : core.ops.range.Range Std.Usize)
  (out : story.Open) («at» : Array Std.Usize 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × story.Open × (Array
    Std.Usize 5#usize)) story.Open)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some i2 =>
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Bunch)
        bunches i2
    let kind ← lift (UScalar.cast .Usize b1.kind)
    let b2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Bunch)
        bunches i2
    let i3 ← Array.index_usize «at» kind
    let out1 ←
      list.List.open_bunch
        {
          coin := n,
          positions := v,
          held := b,
          born := i,
          story := s,
          mu := a,
          chain := a1,
          points := v1,
          picks := v2,
          numbers := v3,
          bodies := v4,
          sent := a2,
          quarrel := o,
          signed := i1
        } b2 i3 out
    let b3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice story.Bunch)
        bunches i2
    let i4 ← Array.index_usize «at» kind
    let i5 ← i4 + b3.count
    let a3 ← Array.update «at» kind i5
    ok (cont (iter1, out1, a3))

/-- [frazil_robust::list::{frazil_robust::list::List}::open]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.open_loop
  (iter : core.ops.range.Range Std.Usize) (n : frazil.view.Name)
  (v : alloc.vec.Vec (frazil.view.Name × frazil.view.Name)) (b : Bool)
  (i : Std.U64) (s : story.Story) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v1 : alloc.vec.Vec seed_engine.k.K)
  (v2 : alloc.vec.Vec moulin_core.pick.Pick) (v3 : alloc.vec.Vec Std.U64)
  (v4 : alloc.vec.Vec list.Body) (a2 : Array story.Open 5#usize)
  (o : Option (story.Quarrel × story.Open)) (i1 : Std.U64)
  (bunches : alloc.vec.Vec story.Bunch) (out : story.Open)
  («at» : Array Std.Usize 5#usize) :
  Result story.Open
  := do
  loop
    (fun (iter1, out1, at1) => list.List.open_loop.body n v b i s a a1 v1 v2 v3
      v4 a2 o i1 bunches iter1 out1 at1)
    (iter, out, «at»)

/-- [frazil_robust::list::{frazil_robust::list::List}::open]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.open
  (self : list.List) (h : holder.Holder) (height : Std.Usize) :
  Result story.Open
  := do
  let g ← holder.Holder.group h
  let bunches ← story.Story.bunches self.story g height
  let out ← story.Open.Insts.CoreDefaultDefault.default
  let «at» := Array.repeat 5#usize 0#usize
  let i := alloc.vec.Vec.len bunches
  list.List.open_loop { start := 0#usize, «end» := i } self.coin self.positions
    self.held self.born self.story self.mu self.chain self.points self.picks
    self.numbers self.bodies self.sent self.quarrel self.signed bunches out
    «at»

/-- [frazil_robust::list::{frazil_robust::list::List}::sketches]: loop body 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.sketches_loop0.body
  (me : Std.Usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (over_k : alloc.vec.Vec frazil.sources.Want)
  (over_p : alloc.vec.Vec frazil.sources.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    frazil.sources.Want) × (alloc.vec.Vec frazil.sources.Want)) ((alloc.vec.Vec
    frazil.sources.Want) × (alloc.vec.Vec frazil.sources.Want)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (over_k, over_p))
  | some o1 =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let w ← story.Quarrel.mask me i 0#usize
    let over_k1 ← alloc.vec.Vec.push over_k w
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let w1 ← story.Quarrel.mask me i1 1#usize
    let over_p1 ← alloc.vec.Vec.push over_p w1
    ok (cont (iter1, over_k1, over_p1))

/-- [frazil_robust::list::{frazil_robust::list::List}::sketches]: loop 0:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.sketches_loop0
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (others : alloc.vec.Vec Std.Usize)
  (over_k : alloc.vec.Vec frazil.sources.Want)
  (over_p : alloc.vec.Vec frazil.sources.Want) :
  Result ((alloc.vec.Vec frazil.sources.Want) × (alloc.vec.Vec
    frazil.sources.Want))
  := do
  loop
    (fun (iter1, over_k1, over_p1) => list.List.sketches_loop0.body me others
      iter1 over_k1 over_p1)
    (iter, over_k, over_p)

/-- [frazil_robust::list::{frazil_robust::list::List}::sketches]: loop body 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil_robust.list.List.sketches_loop1.body
  (s : frazil.key.Share) (k : seed_engine.keys.Keys)
  (s1 : seed_engine.firm.claims.Signer) (r : seed_engine.firm.claims.Roster)
  (c : seed_engine.firm.crew.Crew)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable) (p : (Std.U64 × Std.U64))
  (bunches : alloc.vec.Vec story.Bunch) (me : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (counts : Array Std.Usize 2#usize)
  (masks : frazil.sources.Expanded) (weights : story.Open)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec seed_engine.k.K)
  (v1 : alloc.vec.Vec seed_engine.large.Six) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.large.Six)) ((alloc.vec.Vec
    seed_engine.k.K) × (alloc.vec.Vec seed_engine.large.Six)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some o1 =>
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v2 i
    let g ←
      holder.Holder.group
        {
          share := s,
          keys := k,
          signer := s1,
          roster := r,
          crew := c,
          layer := z,
          table := ot,
          without := p
        }
    let s2 := alloc.vec.Vec.deref bunches
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let o2 ← story.Open.pads a g.kid s2 me i1
    let (k1, p1) ← story.Open.under o2 weights
    let k2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) masks.own_k o1
    let k3 ← seed_engine.k.K.plus k1 k2
    let k4 ← ct.open seed_engine.k.K.Insts.CoreMarkerCopy k3
    let v3 ← alloc.vec.Vec.push v k4
    let i2 ← Array.index_usize counts 1#usize
    if i2 > 0#usize
    then
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.large.Six) masks.own_p o1
      let s4 ← seed_engine.large.Six.minus p1 s3
      let s5 ← ct.open seed_engine.large.Six.Insts.CoreMarkerCopy s4
      let v4 ← alloc.vec.Vec.push v1 s5
      ok (cont (iter1, v3, v4))
    else ok (cont (iter1, v3, v1))

/-- [frazil_robust::list::{frazil_robust::list::List}::sketches]: loop 1:
    Source: 'frazil-robust/src/list.rs' -/
@[rust_loop]
def _root_.frazil_robust.list.List.sketches_loop1
  (iter : core.ops.range.Range Std.Usize) (s : frazil.key.Share)
  (k : seed_engine.keys.Keys) (s1 : seed_engine.firm.claims.Signer)
  (r : seed_engine.firm.claims.Roster) (c : seed_engine.firm.crew.Crew)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable) (p : (Std.U64 × Std.U64))
  (bunches : alloc.vec.Vec story.Bunch) (me : Std.Usize)
  (others : alloc.vec.Vec Std.Usize) (counts : Array Std.Usize 2#usize)
  (masks : frazil.sources.Expanded) (weights : story.Open)
  (v : alloc.vec.Vec seed_engine.k.K)
  (v1 : alloc.vec.Vec seed_engine.large.Six) :
  Result ((alloc.vec.Vec seed_engine.k.K) × (alloc.vec.Vec
    seed_engine.large.Six))
  := do
  loop
    (fun (iter1, v2, v3) => list.List.sketches_loop1.body s k s1 r c z ot p
      bunches me others counts masks weights iter1 v2 v3)
    (iter, v, v1)

/-- [frazil_robust::list::{frazil_robust::list::List}::sketches]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.sketches
  (self : list.List) (h : holder.Holder) (q : story.Quarrel) :
  Result story.Open
  := do
  let g ← holder.Holder.group h
  let bunches ← story.Story.bunches self.story g q.height
  let me ← holder.Holder.me h
  let i ← 1#u32 <<< me
  let i1 ← lift (~~~ i)
  let i2 ← lift (self.story.signers &&& i1)
  let others ← seed_engine.program.members i2
  let s := alloc.vec.Vec.deref bunches
  let counts ← story.counts s
  let i3 := alloc.vec.Vec.len others
  let (over_k, over_p) ←
    list.List.sketches_loop0 { start := 0#usize, «end» := i3 } me others
      (alloc.vec.Vec.new frazil.sources.Want) (alloc.vec.Vec.new
      frazil.sources.Want)
  let a ← story.Quarrel.masks q
  let s1 := alloc.vec.Vec.deref over_k
  let s2 := alloc.vec.Vec.deref over_p
  let masks ← frazil.sources.expand h.keys a s1 s2
  let weights ← story.Quarrel.weights q counts
  let i4 := alloc.vec.Vec.len others
  let v := alloc.vec.Vec.with_capacity seed_engine.k.K i4
  let i5 := alloc.vec.Vec.len others
  let v1 := alloc.vec.Vec.with_capacity seed_engine.large.Six i5
  let i6 := alloc.vec.Vec.len others
  let (v2, v3) ←
    list.List.sketches_loop1 { start := 0#usize, «end» := i6 } h.share 
      h.keys h.signer h.roster h.crew h.layer h.table h.without bunches me
      others counts masks weights v v1
  ok { k := v2, p := v3 }

/-- [frazil_robust::list::{frazil_robust::list::List}::dispute]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.dispute
  (self : list.List) (h : holder.Holder) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    list.List × holder.Holder)
  := do
  let i := Slice.len b
  if i < 65#usize
  then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, h)
  else
    let i1 := Slice.len b
    let i2 ← Slice.index_usize b 0#usize
    let i3 ← lift (UScalar.cast_fromBool .Usize (i2 > 0#u8))
    let i4 ← 64#usize * i3
    let i5 ← 65#usize + i4
    if i1 != i5
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self, h)
    else
      let i6 ← Slice.index_usize b 0#usize
      let height ← lift (UScalar.cast .Usize i6)
      let dl := Array.repeat 64#usize 0#u8
      let i7 := alloc.vec.Vec.len self.bodies
      if height > i7
      then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
      else
        let b1 := core.option.Option.is_some self.quarrel
        if b1
        then
          let i8 ← rule.ONE_ANSWER
          let b2 ← holder.Holder.holds h i8
          if b2
          then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
          else
            if height > 0#usize
            then
              let i9 ← rule.HEIGHT
              let b3 ← holder.Holder.holds h i9
              if b3
              then
                let i10 ← height - 1#usize
                let b4 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    list.Body) self.bodies i10
                let s ← lift (Array.to_slice b4.chain)
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                    { start := 65#usize }
                let b5 ← seed_engine.hash.same s s1
                let b6 ← ct.open core.core.marker.CopyBool b5
                if b6
                then
                  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut dl)
                  let s3 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                      { start := 1#usize, «end» := 65#usize }
                  let s4 ←
                    core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
                  let a ← story.Story.d self.story
                  let dl1 := to_slice_mut_back s4
                  let sketches ←
                    list.List.sketches self h { d := a, height, dl := dl1 }
                  let «open» ← list.List.open self h height
                  let s5 := alloc.vec.Vec.deref «open».k
                  ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s5
                  let out ← story.Open.put sketches (alloc.vec.Vec.new Std.U8)
                  let g ← holder.Holder.group h
                  let i11 ← holder.Holder.me h
                  let r ←
                    case.dispute (g, h.keys.terms, i11) (self.story,
                      { d := a, height, dl := dl1 }) «open» sketches
                  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue val =>
                    let (case1, shadow) := val
                    let s6 := alloc.vec.Vec.deref case1
                    let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                    let (r1, h1) ← case.prove h (s6, s7) shadow none
                    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                    match cf1 with
                    | core.ops.control_flow.ControlFlow.Continue val1 =>
                      let s8 := alloc.vec.Vec.deref val1
                      let out1 ←
                        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out
                          s8
                      ok (core.result.Result.Ok out1,
                        {
                          self
                            with
                            quarrel :=
                              (some ({ d := a, height, dl := dl1 }, sketches)),
                            signed := 0#u64
                        }, h1)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r2 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          (alloc.vec.Vec Std.U8) (core.convert.FromSame
                          seed_engine.Abort) residual
                      ok (r2, self, h1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r1 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        seed_engine.Abort) residual
                    ok (r1, self, h)
                else
                  ok (core.result.Result.Err seed_engine.Abort.Test, self, h)
              else
                let (s, to_slice_mut_back) ← lift (Array.to_slice_mut dl)
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                    { start := 1#usize, «end» := 65#usize }
                let s2 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
                let a ← story.Story.d self.story
                let dl1 := to_slice_mut_back s2
                let sketches ←
                  list.List.sketches self h { d := a, height, dl := dl1 }
                let «open» ← list.List.open self h height
                let s3 := alloc.vec.Vec.deref «open».k
                ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s3
                let out ← story.Open.put sketches (alloc.vec.Vec.new Std.U8)
                let g ← holder.Holder.group h
                let i10 ← holder.Holder.me h
                let r ←
                  case.dispute (g, h.keys.terms, i10) (self.story,
                    { d := a, height, dl := dl1 }) «open» sketches
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let (case1, shadow) := val
                  let s4 := alloc.vec.Vec.deref case1
                  let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                  let (r1, h1) ← case.prove h (s4, s5) shadow none
                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                  match cf1 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let s6 := alloc.vec.Vec.deref val1
                    let out1 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
                    ok (core.result.Result.Ok out1,
                      {
                        self
                          with
                          quarrel :=
                            (some ({ d := a, height, dl := dl1 }, sketches)),
                          signed := 0#u64
                      }, h1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r2 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        seed_engine.Abort) residual
                    ok (r2, self, h1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r1 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r1, self, h)
            else
              let (s, to_slice_mut_back) ← lift (Array.to_slice_mut dl)
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                  { start := 1#usize, «end» := 65#usize }
              let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
              let a ← story.Story.d self.story
              let dl1 := to_slice_mut_back s2
              let sketches ←
                list.List.sketches self h { d := a, height, dl := dl1 }
              let «open» ← list.List.open self h height
              let s3 := alloc.vec.Vec.deref «open».k
              ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s3
              let out ← story.Open.put sketches (alloc.vec.Vec.new Std.U8)
              let g ← holder.Holder.group h
              let i9 ← holder.Holder.me h
              let r ←
                case.dispute (g, h.keys.terms, i9) (self.story,
                  { d := a, height, dl := dl1 }) «open» sketches
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (case1, shadow) := val
                let s4 := alloc.vec.Vec.deref case1
                let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                let (r1, h1) ← case.prove h (s4, s5) shadow none
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let s6 := alloc.vec.Vec.deref val1
                  let out1 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
                  ok (core.result.Result.Ok out1,
                    {
                      self
                        with
                        quarrel :=
                          (some ({ d := a, height, dl := dl1 }, sketches)),
                        signed := 0#u64
                    }, h1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r2 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r2, self, h1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self, h)
        else
          if height > 0#usize
          then
            let i8 ← rule.HEIGHT
            let b2 ← holder.Holder.holds h i8
            if b2
            then
              let i9 ← height - 1#usize
              let b3 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  list.Body) self.bodies i9
              let s ← lift (Array.to_slice b3.chain)
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                  { start := 65#usize }
              let b4 ← seed_engine.hash.same s s1
              let b5 ← ct.open core.core.marker.CopyBool b4
              if b5
              then
                let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut dl)
                let s3 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                    { start := 1#usize, «end» := 65#usize }
                let s4 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
                let a ← story.Story.d self.story
                let dl1 := to_slice_mut_back s4
                let sketches ←
                  list.List.sketches self h { d := a, height, dl := dl1 }
                let «open» ← list.List.open self h height
                let s5 := alloc.vec.Vec.deref «open».k
                ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s5
                let out ← story.Open.put sketches (alloc.vec.Vec.new Std.U8)
                let g ← holder.Holder.group h
                let i10 ← holder.Holder.me h
                let r ←
                  case.dispute (g, h.keys.terms, i10) (self.story,
                    { d := a, height, dl := dl1 }) «open» sketches
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let (case1, shadow) := val
                  let s6 := alloc.vec.Vec.deref case1
                  let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                  let (r1, h1) ← case.prove h (s6, s7) shadow none
                  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                  match cf1 with
                  | core.ops.control_flow.ControlFlow.Continue val1 =>
                    let s8 := alloc.vec.Vec.deref val1
                    let out1 ←
                      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s8
                    ok (core.result.Result.Ok out1,
                      {
                        self
                          with
                          quarrel :=
                            (some ({ d := a, height, dl := dl1 }, sketches)),
                          signed := 0#u64
                      }, h1)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r2 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        (alloc.vec.Vec Std.U8) (core.convert.FromSame
                        seed_engine.Abort) residual
                    ok (r2, self, h1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r1 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r1, self, h)
              else ok (core.result.Result.Err seed_engine.Abort.Test, self, h)
            else
              let (s, to_slice_mut_back) ← lift (Array.to_slice_mut dl)
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                  { start := 1#usize, «end» := 65#usize }
              let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
              let a ← story.Story.d self.story
              let dl1 := to_slice_mut_back s2
              let sketches ←
                list.List.sketches self h { d := a, height, dl := dl1 }
              let «open» ← list.List.open self h height
              let s3 := alloc.vec.Vec.deref «open».k
              ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s3
              let out ← story.Open.put sketches (alloc.vec.Vec.new Std.U8)
              let g ← holder.Holder.group h
              let i9 ← holder.Holder.me h
              let r ←
                case.dispute (g, h.keys.terms, i9) (self.story,
                  { d := a, height, dl := dl1 }) «open» sketches
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue val =>
                let (case1, shadow) := val
                let s4 := alloc.vec.Vec.deref case1
                let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
                let (r1, h1) ← case.prove h (s4, s5) shadow none
                let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
                match cf1 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  let s6 := alloc.vec.Vec.deref val1
                  let out1 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
                  ok (core.result.Result.Ok out1,
                    {
                      self
                        with
                        quarrel :=
                          (some ({ d := a, height, dl := dl1 }, sketches)),
                        signed := 0#u64
                    }, h1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r2 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      seed_engine.Abort) residual
                  ok (r2, self, h1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r1, self, h)
          else
            let (s, to_slice_mut_back) ← lift (Array.to_slice_mut dl)
            let s1 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := 1#usize, «end» := 65#usize }
            let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
            let a ← story.Story.d self.story
            let dl1 := to_slice_mut_back s2
            let sketches ←
              list.List.sketches self h { d := a, height, dl := dl1 }
            let «open» ← list.List.open self h height
            let s3 := alloc.vec.Vec.deref «open».k
            ct.open_slice seed_engine.k.K.Insts.CoreMarkerCopy s3
            let out ← story.Open.put sketches (alloc.vec.Vec.new Std.U8)
            let g ← holder.Holder.group h
            let i8 ← holder.Holder.me h
            let r ←
              case.dispute (g, h.keys.terms, i8) (self.story,
                { d := a, height, dl := dl1 }) «open» sketches
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val =>
              let (case1, shadow) := val
              let s4 := alloc.vec.Vec.deref case1
              let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
              let (r1, h1) ← case.prove h (s4, s5) shadow none
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let s6 := alloc.vec.Vec.deref val1
                let out1 ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
                ok (core.result.Result.Ok out1,
                  {
                    self
                      with
                      quarrel :=
                        (some ({ d := a, height, dl := dl1 }, sketches)),
                      signed := 0#u64
                  }, h1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    seed_engine.Abort) residual
                ok (r2, self, h1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  seed_engine.Abort) residual
              ok (r1, self, h)

/-- [frazil_robust::list::{frazil_robust::list::List}::sign]:
    Source: 'frazil-robust/src/list.rs' -/
def _root_.frazil_robust.list.List.sign
  (self : list.List) (h : holder.Holder) (l : Std.Usize) (ring : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    list.List × holder.Holder)
  := do
  match self.quarrel with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
  | some p =>
    let (q, sent) := p
    let i ← holder.Holder.me h
    let i1 ← 1#u32 <<< i
    let i2 ← lift (~~~ i1)
    let others ← lift (self.story.signers &&& i2)
    let me ← holder.Holder.me h
    if l >= 32#usize
    then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
    else
      let i3 ← others >>> l
      let i4 ← lift (i3 &&& 1#u32)
      if i4 = 0#u32
      then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
      else
        if ring > 1#usize
        then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
        else
          if ring = 1#usize
          then
            let b ← alloc.vec.Vec.is_empty Global sent.p
            if b
            then ok (core.result.Result.Err seed_engine.Abort.Order, self, h)
            else
              let i5 ← 2#usize * l
              let i6 ← i5 + ring
              let i7 ← self.signed >>> i6
              let i8 ← lift (i7 &&& 1#u64)
              if i8 = 1#u64
              then ok (core.result.Result.Err seed_engine.Abort.Used, self, h)
              else
                let again ← list.List.sketches self h q
                let i9 ← 1#u32 <<< l
                let i10 ← i9 - 1#u32
                let i11 ← lift (others &&& i10)
                let i12 ← core.num.U32.count_ones i11
                let rank ← lift (UScalar.cast .Usize i12)
                let values ← list.sketch sent ring rank
                let now ← list.sketch again ring rank
                let g ← holder.Holder.group h
                let key ← seed_engine.firm.crew.layers h.keys g.kid
                let b1 ←
                  alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8
                    values now
                if b1
                then
                  ok (core.result.Result.Err seed_engine.Abort.Test, self, h)
                else
                  let v ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (Array.Insts.ZeroizeZeroize 32#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes))) key
                  let a ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      (Array Std.U8 32#usize)) v l
                  let s ← lift (Array.to_slice a)
                  let v1 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (Array.Insts.ZeroizeZeroize 32#usize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes))) h.layer
                  let a1 ←
                    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                      (Array Std.U8 32#usize)) v1 l
                  let s1 ← lift (Array.to_slice a1)
                  let b2 ← seed_engine.hash.same s s1
                  let b3 ← ct.open core.core.marker.CopyBool b2
                  if b3
                  then
                    let g1 ← holder.Holder.group h
                    let v2 ← story.Story.bunches self.story g1 q.height
                    let s2 := alloc.vec.Vec.deref v2
                    let a2 ← story.counts s2
                    let count ← Array.index_usize a2 ring
                    let i13 ← rule.SKETCH_VIEW
                    let b4 ← holder.Holder.holds h i13
                    let (q1, count1) ← story.Quarrel.seen q count b4
                    let g2 ← holder.Holder.group h
                    let i14 ←
                      core.cmp.Ord.min.trait_default core.cmp.OrdUsize me l
                    let i15 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize me l
                    let on ←
                      story.Quarrel.digest q1 g2.kid (i14, i15) ring count1
                    let i16 ← 2#usize * l
                    let i17 ← i16 + ring
                    let i18 ← 1#u64 <<< i17
                    let i19 ← lift (self.signed ||| i18)
                    let g3 ← frazil.key.Share.impl.group h.share
                    let s3 := alloc.vec.Vec.deref values
                    let (v3, s4) ←
                      seed_engine.firm.claims.Signer.sign h.signer g3.kid
                        seed_engine.firm.claims.Tag.Sketch on s3
                    ok (core.result.Result.Ok v3, { self with signed := i19 },
                      { h with signer := s4 })
                  else
                    let i13 ← rule.FROM_SEEDS
                    let b4 ← holder.Holder.holds h i13
                    if b4
                    then
                      ok (core.result.Result.Err seed_engine.Abort.Test, self,
                        h)
                    else
                      let g1 ← holder.Holder.group h
                      let v2 ← story.Story.bunches self.story g1 q.height
                      let s2 := alloc.vec.Vec.deref v2
                      let a2 ← story.counts s2
                      let count ← Array.index_usize a2 ring
                      let i14 ← rule.SKETCH_VIEW
                      let b5 ← holder.Holder.holds h i14
                      let (q1, count1) ← story.Quarrel.seen q count b5
                      let g2 ← holder.Holder.group h
                      let i15 ←
                        core.cmp.Ord.min.trait_default core.cmp.OrdUsize me l
                      let i16 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize me l
                      let on ←
                        story.Quarrel.digest q1 g2.kid (i15, i16) ring count1
                      let i17 ← 2#usize * l
                      let i18 ← i17 + ring
                      let i19 ← 1#u64 <<< i18
                      let i20 ← lift (self.signed ||| i19)
                      let g3 ← frazil.key.Share.impl.group h.share
                      let s3 := alloc.vec.Vec.deref values
                      let (v3, s4) ←
                        seed_engine.firm.claims.Signer.sign h.signer 
                          g3.kid seed_engine.firm.claims.Tag.Sketch on s3
                      ok (core.result.Result.Ok v3,
                        { self with signed := i20 }, { h with signer := s4 })
          else
            let i5 ← 2#usize * l
            let i6 ← i5 + ring
            let i7 ← self.signed >>> i6
            let i8 ← lift (i7 &&& 1#u64)
            if i8 = 1#u64
            then ok (core.result.Result.Err seed_engine.Abort.Used, self, h)
            else
              let again ← list.List.sketches self h q
              let i9 ← 1#u32 <<< l
              let i10 ← i9 - 1#u32
              let i11 ← lift (others &&& i10)
              let i12 ← core.num.U32.count_ones i11
              let rank ← lift (UScalar.cast .Usize i12)
              let values ← list.sketch sent ring rank
              let now ← list.sketch again ring rank
              let g ← holder.Holder.group h
              let key ← seed_engine.firm.crew.layers h.keys g.kid
              let b ←
                alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU8
                  values now
              if b
              then ok (core.result.Result.Err seed_engine.Abort.Test, self, h)
              else
                let v ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
                    key
                let a ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Array Std.U8 32#usize)) v l
                let s ← lift (Array.to_slice a)
                let v1 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
                    h.layer
                let a1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    (Array Std.U8 32#usize)) v1 l
                let s1 ← lift (Array.to_slice a1)
                let b1 ← seed_engine.hash.same s s1
                let b2 ← ct.open core.core.marker.CopyBool b1
                if b2
                then
                  let g1 ← holder.Holder.group h
                  let v2 ← story.Story.bunches self.story g1 q.height
                  let s2 := alloc.vec.Vec.deref v2
                  let a2 ← story.counts s2
                  let count ← Array.index_usize a2 ring
                  let i13 ← rule.SKETCH_VIEW
                  let b3 ← holder.Holder.holds h i13
                  let (q1, count1) ← story.Quarrel.seen q count b3
                  let g2 ← holder.Holder.group h
                  let i14 ←
                    core.cmp.Ord.min.trait_default core.cmp.OrdUsize me l
                  let i15 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize me l
                  let on ←
                    story.Quarrel.digest q1 g2.kid (i14, i15) ring count1
                  let i16 ← 2#usize * l
                  let i17 ← i16 + ring
                  let i18 ← 1#u64 <<< i17
                  let i19 ← lift (self.signed ||| i18)
                  let g3 ← frazil.key.Share.impl.group h.share
                  let s3 := alloc.vec.Vec.deref values
                  let (v3, s4) ←
                    seed_engine.firm.claims.Signer.sign h.signer g3.kid
                      seed_engine.firm.claims.Tag.Sketch on s3
                  ok (core.result.Result.Ok v3, { self with signed := i19 },
                    { h with signer := s4 })
                else
                  let i13 ← rule.FROM_SEEDS
                  let b3 ← holder.Holder.holds h i13
                  if b3
                  then
                    ok (core.result.Result.Err seed_engine.Abort.Test, self, h)
                  else
                    let g1 ← holder.Holder.group h
                    let v2 ← story.Story.bunches self.story g1 q.height
                    let s2 := alloc.vec.Vec.deref v2
                    let a2 ← story.counts s2
                    let count ← Array.index_usize a2 ring
                    let i14 ← rule.SKETCH_VIEW
                    let b4 ← holder.Holder.holds h i14
                    let (q1, count1) ← story.Quarrel.seen q count b4
                    let g2 ← holder.Holder.group h
                    let i15 ←
                      core.cmp.Ord.min.trait_default core.cmp.OrdUsize me l
                    let i16 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize me l
                    let on ←
                      story.Quarrel.digest q1 g2.kid (i15, i16) ring count1
                    let i17 ← 2#usize * l
                    let i18 ← i17 + ring
                    let i19 ← 1#u64 <<< i18
                    let i20 ← lift (self.signed ||| i19)
                    let g3 ← frazil.key.Share.impl.group h.share
                    let s3 := alloc.vec.Vec.deref values
                    let (v3, s4) ←
                      seed_engine.firm.claims.Signer.sign h.signer g3.kid
                        seed_engine.firm.claims.Tag.Sketch on s3
                    ok (core.result.Result.Ok v3, { self with signed := i20 },
                      { h with signer := s4 })

end frazil_robust
