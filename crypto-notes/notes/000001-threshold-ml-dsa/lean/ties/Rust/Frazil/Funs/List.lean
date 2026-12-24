-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
import Rust.Frazil.Funs.AllocSrcVecMod
import Rust.Frazil.Funs.Garble
import Rust.Frazil.Funs.Key
import Rust.Frazil.Funs.Profile
import Rust.Frazil.Funs.Rule
import Rust.Frazil.Funs.Sealed
import Rust.Frazil.Funs.Sources
import Rust.Frazil.Funs.Stock
import Rust.Frazil.Funs.View
import Rust.Frazil.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::list::{frazil::list::Signer}::holds]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.holds
  (self : list.Signer) (rule1 : Std.U64) : Result Bool := do
  let (i, _) := self.without
  rule.holds i rule1

/-- [frazil::list::levers::{frazil::list::List}::zeros]:
    Source: 'frazil/src/list/levers.rs' -/
def _root_.frazil.list.levers.List.zeros
  (self : list.List) (signer : list.Signer) : Result Std.Usize := do
  let i ← rule.ZEROS
  let b ← list.Signer.holds signer i
  let i1 ← lift (UScalar.cast_fromBool .Usize (self.index && b))
  view.ZEROS * i1

/-- [frazil::list::levers::{frazil::list::List}::put_zeros]:
    Source: 'frazil/src/list/levers.rs' -/
def _root_.frazil.list.levers.List.put_zeros
  (self : list.List) (signer : list.Signer) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len out
  let i1 ← list.levers.List.zeros self signer
  let i2 ← i + i1
  alloc.vec.Vec.resize core.clone.CloneU8 out i2 0#u8

/-- [frazil::list::levers::{frazil::list::List}::keep_rest]:
    Source: 'frazil/src/list/levers.rs' -/
def _root_.frazil.list.levers.List.keep_rest
  (self : list.List) (signer : list.Signer) (p : (Std.Usize × Std.Usize))
  (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let (start, «at») := p
  if self.index
  then
    let i ← list.levers.List.zeros self signer
    let «end» ← «at» + i
    let i1 ← rule.REST_CHAIN
    let b ← list.Signer.holds signer i1
    let out1 ←
      if b
      then ok out
      else
        do
        let i2 := alloc.vec.Vec.len self.accept
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) out
            { start }
        let s1 ← view.wrap self.d i2 self.chain s
        let i3 := alloc.vec.Vec.len self.accept
        let out2 := index_mut_back s1
        let (s2, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) out2 { start, «end» }
        let s3 ← view.wrap self.d i3 self.chain s2
        ok (index_mut_back1 s3)
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «end» }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let v1 ← alloc.vec.Vec.push self.rests v
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «end» }
    let s2 ←
      Slice.Insts.ZeroizeZeroize.zeroize U8.Insts.ZeroizeDefaultIsZeroes s1
    let out2 := index_mut_back s2
    let out3 ← alloc.vec.Vec.truncate Global out2 «end»
    ok ({ self with rests := v1 }, out3)
  else ok (self, out)

/-- [frazil::list::levers::{frazil::list::List}::take_rest]:
    Source: 'frazil/src/list/levers.rs' -/
def _root_.frazil.list.levers.List.take_rest
  (self : list.List) (position : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U8)) × list.List)
  := do
  let i := alloc.vec.Vec.len self.rests
  let (v, v1) ←
    if position < i
    then
      do
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.rests position
      let (v3, v4) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v2
      let v5 := index_mut_back v4
      ok (v5, v3)
    else ok (self.rests, alloc.vec.Vec.new Std.U8)
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  ok (z, { self with rests := v })

/-- [frazil::list::COIN]
    Source: 'frazil/src/list.rs' -/
@[global_simps, irreducible] def _root_.frazil.list.COIN : Std.U8 := 0#u8

/-- [frazil::list::KEYS]
    Source: 'frazil/src/list.rs' -/
@[global_simps, irreducible] def _root_.frazil.list.KEYS : Std.U8 := 1#u8

/-- [frazil::list::KEEPERS]
    Source: 'frazil/src/list.rs' -/
@[global_simps, irreducible] def _root_.frazil.list.KEEPERS : Std.U8 := 2#u8

/-- [frazil::list::BODY]
    Source: 'frazil/src/list.rs' -/
@[global_simps, irreducible] def _root_.frazil.list.BODY : Std.U8 := 3#u8

/-- [frazil::list::MASK]
    Source: 'frazil/src/list.rs' -/
@[global_simps, irreducible] def _root_.frazil.list.MASK : Std.U8 := 4#u8

/-- [frazil::list::{impl core::ops::drop::Drop for frazil::list::List}::drop]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.Insts.CoreOpsDropDrop.drop
  (self : list.List) : Result list.List := do
  let k ←
    zeroize.Zeroize.Blanket.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes self.own
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.rests
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.chain
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) self.points
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.numbers
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.accept
  ok
    {
      self
        with
        chain := a,
        points := v1,
        numbers := v2,
        accept := v3,
        own := k,
        rests := v
    }

/-- [frazil::list::{impl core::clone::Clone for frazil::list::Waiting}::clone]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Waiting.Insts.CoreCloneClone.clone
  (self : list.Waiting) : Result list.Waiting := do
  ok self

/-- Trait implementation: [frazil::list::{impl core::clone::Clone for frazil::list::Waiting}]
    Source: 'frazil/src/list.rs' -/
@[reducible]
def _root_.frazil.list.Waiting.Insts.CoreCloneClone : core.clone.Clone list.Waiting := {
  clone := list.Waiting.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil::list::{impl core::marker::Copy for frazil::list::Waiting}]
    Source: 'frazil/src/list.rs' -/
@[reducible]
def _root_.frazil.list.Waiting.Insts.CoreMarkerCopy : core.marker.Copy list.Waiting := {
  cloneInst := list.Waiting.Insts.CoreCloneClone
}

/-- Trait implementation: [frazil::list::{impl core::marker::StructuralPartialEq for frazil::list::Waiting}]
    Source: 'frazil/src/list.rs' -/
@[reducible]
def _root_.frazil.list.Waiting.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq list.Waiting := {
}

/-- [frazil::list::{impl core::cmp::PartialEq<frazil::list::Waiting> for frazil::list::Waiting}::eq]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Waiting.Insts.CoreCmpPartialEqWaiting.eq
  (self : list.Waiting) (other : list.Waiting) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.list
      other.list
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.mu
        other.mu
    if b1
    then
      if self.signers = other.signers
      then view.Name.Insts.CoreCmpPartialEqName.eq self.coin other.coin
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil::list::{impl core::cmp::PartialEq<frazil::list::Waiting> for frazil::list::Waiting}]
    Source: 'frazil/src/list.rs' -/
@[reducible]
impl_def list.Waiting.Insts.CoreCmpPartialEqWaiting : core.cmp.PartialEq
  list.Waiting list.Waiting := {
  eq := list.Waiting.Insts.CoreCmpPartialEqWaiting.eq
  ne := core.cmp.PartialEq.ne.trait_default
    list.Waiting.Insts.CoreCmpPartialEqWaiting
}

/-- [frazil::list::{impl core::cmp::Eq for frazil::list::Waiting}::assert_fields_are_eq]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Waiting.Insts.CoreCmpEq.assert_fields_are_eq
  (self : list.Waiting) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil::list::{impl core::cmp::Eq for frazil::list::Waiting}]
    Source: 'frazil/src/list.rs' -/
@[reducible]
def _root_.frazil.list.Waiting.Insts.CoreCmpEq : core.cmp.Eq list.Waiting := {
  partialEqInst := list.Waiting.Insts.CoreCmpPartialEqWaiting
  assert_fields_are_eq := list.Waiting.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- Trait implementation: [frazil::list::{impl core::ops::drop::Drop for frazil::list::List}]
    Source: 'frazil/src/list.rs' -/
@[reducible]
def _root_.frazil.list.List.Insts.CoreOpsDropDrop : core.ops.drop.Drop list.List := {
  drop := list.List.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::list::{impl core::ops::drop::Drop for frazil::list::Seeds}::drop]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Seeds.Insts.CoreOpsDropDrop.drop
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

/-- Trait implementation: [frazil::list::{impl core::ops::drop::Drop for frazil::list::Seeds}]
    Source: 'frazil/src/list.rs' -/
@[reducible]
def _root_.frazil.list.Seeds.Insts.CoreOpsDropDrop : core.ops.drop.Drop list.Seeds := {
  drop := list.Seeds.Insts.CoreOpsDropDrop.drop
}

/-- [frazil::list::{frazil::list::Seeds}::take]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Seeds.take
  (self : list.Seeds) (p : profile.Profile) (drawn : sources.Expanded)
  (rank : Std.Usize) (t : (Std.Usize × Std.Usize × Bool)) :
  Result (Std.Usize × list.Seeds)
  := do
  let (k, «at», first) := t
  let i ← profile.Profile.impl.late p
  let i1 ← i + 1#usize
  let i2 ← lift (UScalar.cast_fromBool .Usize first)
  let i3 ← 1#usize + i2
  let len ← i1 * i3
  let i4 ← 2#usize * p.t
  let i5 ← i4 * k
  let i6 ← 2#usize * p.t
  let i7 ← k + 1#usize
  let i8 ← i6 * i7
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.k.K) drawn.k { start := i5, «end» := i8 }
  let v ← alloc.slice.Slice.to_vec seed_engine.k.K.Insts.CoreCloneClone s
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut self.own)
  let i9 ← p.t * k
  let i10 ← i9 + rank
  let i11 ← 2#usize * i10
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      seed_engine.k.K) drawn.own_k { start := i11 }
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      seed_engine.k.K) s2 { «end» := 2#usize }
  let s4 ←
    core.slice.Slice.copy_from_slice seed_engine.k.K.Insts.CoreMarkerCopy s1 s3
  let i12 ← «at» + len
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
      seed_engine.large.Six) drawn.p { start := «at», «end» := i12 }
  let v1 ←
    alloc.slice.Slice.to_vec seed_engine.large.Six.Insts.CoreCloneClone s5
  if first
  then
    let i13 ← profile.Profile.impl.late p
    if rank <= i13
    then
      let i14 ← profile.Profile.impl.late p
      let i15 ← «at» + i14
      let i16 ← i15 + 1#usize
      let i17 ← i16 + rank
      let s6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.large.Six) drawn.own_p i17
      let a := to_slice_mut_back s4
      ok (len, { points := v, own := a, blinds := v1, own_key := s6 })
    else
      let a := to_slice_mut_back s4
      ok (len, { self with points := v, own := a, blinds := v1 })
  else
    let a := to_slice_mut_back s4
    ok (len, { self with points := v, own := a, blinds := v1 })

/-- [frazil::list::{frazil::list::Seeds}::terms]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.Seeds.terms_loop.body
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

/-- [frazil::list::{frazil::list::Seeds}::terms]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.Seeds.terms_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.Seeds)
  (bit : seed_engine.k.K) (weight : seed_engine.k.K)
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.Seeds.terms_loop.body self bit weight iter1
      terms1)
    (iter, terms)

/-- [frazil::list::{frazil::list::Seeds}::terms]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Seeds.terms
  (self : list.Seeds) (bit : seed_engine.k.K) (weight : seed_engine.k.K)
  (count : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let terms ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO count
  list.Seeds.terms_loop { start := 0#usize, «end» := count } self bit weight
    terms

/-- [frazil::list::{frazil::list::Pass}::add]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.Pass.add_loop0.body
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
    let block ← sources.seed index i
    let i1 ← Slice.index_usize all l
    let owner ← 1#u32 <<< i1
    let v ←
      alloc.vec.Vec.push self.over_k ({ block, slot, owner } : sources.Want)
    let i2 ← block + 2#usize
    let v1 ← alloc.vec.Vec.push v ({ block := i2, slot, owner } : sources.Want)
    ok (cont (iter1, { self with over_k := v1 }))

/-- [frazil::list::{frazil::list::Pass}::add]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.Pass.add_loop0
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass)
  (all : Slice Std.Usize) (index : Std.Usize) (slot : Std.Usize) :
  Result list.Pass
  := do
  loop
    (fun (iter1, self1) => list.Pass.add_loop0.body all index slot iter1 self1)
    (iter, self)

/-- [frazil::list::{frazil::list::Pass}::add]: loop body 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.Pass.add_loop1.body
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
    let i1 ← sources.keeper_blind index i
    let v ←
      alloc.vec.Vec.push self.over_p
        ({ block := i1, slot := 0#usize, owner := 0#u32 } : sources.Want)
    ok (cont (iter1, { self with over_p := v }))

/-- [frazil::list::{frazil::list::Pass}::add]: loop 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.Pass.add_loop1
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass)
  (all : Slice Std.Usize) (index : Std.Usize) :
  Result list.Pass
  := do
  loop
    (fun (iter1, self1) => list.Pass.add_loop1.body all index iter1 self1)
    (iter, self)

/-- [frazil::list::{frazil::list::Pass}::add]: loop body 2:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.Pass.add_loop2.body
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
    let block ← sources.keeper_key index i
    let i1 ← Slice.index_usize all g
    let owner ← 1#u32 <<< i1
    let v ←
      alloc.vec.Vec.push self.over_p ({ block, slot := 0#usize, owner } :
        sources.Want)
    ok (cont (iter1, { self with over_p := v }))

/-- [frazil::list::{frazil::list::Pass}::add]: loop 2:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.Pass.add_loop2
  (iter : core.ops.range.Range Std.Usize) (self : list.Pass)
  (all : Slice Std.Usize) (index : Std.Usize) :
  Result list.Pass
  := do
  loop
    (fun (iter1, self1) => list.Pass.add_loop2.body all index iter1 self1)
    (iter, self)

/-- [frazil::list::{frazil::list::Pass}::add]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Pass.add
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

/-- [frazil::list::{frazil::list::Pass}::hand]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.Pass.hand_loop.body
  (v : alloc.vec.Vec Std.Usize) (p : profile.Profile)
  (drawn : sources.Expanded) (rank : Std.Usize)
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

/-- [frazil::list::{frazil::list::Pass}::hand]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.Pass.hand_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (p : profile.Profile) (drawn : sources.Expanded) (rank : Std.Usize)
  (out : Slice list.Seeds) («at» : Std.Usize) :
  Result (Slice list.Seeds)
  := do
  loop
    (fun (iter1, out1, at1) => list.Pass.hand_loop.body v p drawn rank iter1
      out1 at1)
    (iter, out, «at»)

/-- [frazil::list::{frazil::list::Pass}::hand]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Pass.hand
  (self : list.Pass) (p : profile.Profile) (drawn : sources.Expanded)
  (rank : Std.Usize) (out : Slice list.Seeds) :
  Result (Slice list.Seeds)
  := do
  let i := alloc.vec.Vec.len self.these
  list.Pass.hand_loop { start := 0#usize, «end» := i } self.these p drawn rank
    out 0#usize

/-- [frazil::list::embed]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.embed_loop.body
  (a : Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bits : Array seed_engine.k.K 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array
    seed_engine.k.K 8#usize)) (Array seed_engine.k.K 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some c =>
    let i ← lift (UScalar.cast .U64 a)
    let i1 ← i >>> c
    let i2 ← lift (i1 &&& 1#u64)
    let a1 ←
      Array.update bits c (Array.make 4#usize [ i2, 0#u64, 0#u64, 0#u64 ] :
        Array Std.U64 4#usize)
    ok (cont (iter1, a1))

/-- [frazil::list::embed]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.embed_loop
  (iter : core.ops.range.Range Std.Usize) (a : Std.U8)
  (bits : Array seed_engine.k.K 8#usize) :
  Result (Array seed_engine.k.K 8#usize)
  := do
  loop
    (fun (iter1, bits1) => list.embed_loop.body a iter1 bits1)
    (iter, bits)

/-- [frazil::list::embed]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.embed
  (z : Array seed_engine.k.K 8#usize) (a : Std.U8) :
  Result seed_engine.k.K
  := do
  let bits := Array.repeat 8#usize seed_engine.k.K.ZERO
  let bits1 ← list.embed_loop { start := 0#usize, «end» := 8#usize } a bits
  let s ← lift (Array.to_slice z)
  let s1 ← lift (Array.to_slice bits1)
  seed_engine.k.K.dot s s1

/-- [frazil::list::modulo]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.modulo (x : Std.U64) (m : Std.U64) : Result Std.U64 := do
  let i ← lift (UScalar.cast .U128 x)
  let i1 ← core.num.U64.MAX / m
  let i2 ← lift (UScalar.cast .U128 i1)
  let i3 ← lift (core.num.U128.wrapping_mul i i2)
  let i4 ← i3 >>> 64#i32
  let guess ← lift (UScalar.cast .U64 i4)
  let i5 ← lift (core.num.U64.wrapping_mul guess m)
  let i6 ← lift (core.num.U64.wrapping_sub x i5)
  let y ← lift (core.num.U64.wrapping_sub i6 m)
  let i7 ← y >>> 63#i32
  let i8 ← core.num.U64.wrapping_neg i7
  let i9 ← lift (m &&& i8)
  ok (core.num.U64.wrapping_add y i9)

/-- [frazil::list::weighed]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.weighed_loop.body
  (weights : Slice Std.I64) (x : Slice Std.U64) (m : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize weights i
    let value ←
      if i1 < 0#i64
      then
        do
        let i2 ← Slice.index_usize x i
        ok (core.num.U64.wrapping_sub m i2)
      else Slice.index_usize x i
    let i2 ← Slice.index_usize weights i
    let i3 ← core.num.I64.unsigned_abs i2
    let i4 ← lift (core.num.U64.wrapping_mul value i3)
    let sum1 ← lift (core.num.U64.wrapping_add sum i4)
    ok (cont (iter1, sum1))

/-- [frazil::list::weighed]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.weighed_loop
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.I64)
  (x : Slice Std.U64) (m : Std.U64) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => list.weighed_loop.body weights x m iter1 sum1)
    (iter, sum)

/-- [frazil::list::weighed]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.weighed
  (weights : Slice Std.I64) (x : Slice Std.U64) (m : Std.U64) :
  Result Std.U64
  := do
  let i := Slice.len weights
  list.weighed_loop { start := 0#usize, «end» := i } weights x m 0#u64

/-- [frazil::list::on_gamma]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.on_gamma_loop.body
  (cc : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (weights : Array Std.I64 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    128#usize)) (Array Std.I64 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some i =>
    let i1 ←
      if i = 0#usize
      then Array.index_usize cc 0#usize
      else do
           let i2 ← Array.index_usize cc i
           2#i64 * i2
    let a ← Array.update weights i i1
    ok (cont (iter1, a))

/-- [frazil::list::on_gamma]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.on_gamma_loop
  (iter : core.ops.range.Range Std.Usize) (cc : Array Std.I64 256#usize)
  (weights : Array Std.I64 128#usize) :
  Result (Array Std.I64 128#usize)
  := do
  loop
    (fun (iter1, weights1) => list.on_gamma_loop.body cc iter1 weights1)
    (iter, weights)

/-- [frazil::list::on_gamma]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.on_gamma
  (cc : Array Std.I64 256#usize) (count : Std.Usize) :
  Result (Array Std.I64 128#usize)
  := do
  let weights := Array.repeat 128#usize 0#i64
  list.on_gamma_loop { start := 0#usize, «end» := count } cc weights

/-- [frazil::list::taps]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.taps_loop.body
  (c : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (places : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Bool))) (alloc.vec.Vec (Std.Usize × Bool)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some b =>
    let i ← Array.index_usize c b
    if i != 0#i64
    then
      let i1 ← 256#usize - b
      let i2 ← Array.index_usize c b
      let places1 ← alloc.vec.Vec.push places (i1, i2 < 0#i64)
      ok (cont (iter1, places1))
    else ok (cont (iter1, places))

/-- [frazil::list::taps]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.taps_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I64 256#usize)
  (places : alloc.vec.Vec (Std.Usize × Bool)) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  loop
    (fun (iter1, places1) => list.taps_loop.body c iter1 places1)
    (iter, places)

/-- [frazil::list::taps]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.taps
  (c : Array Std.I64 256#usize) :
  Result (alloc.vec.Vec (Std.Usize × Bool))
  := do
  let places := alloc.vec.Vec.with_capacity (Std.Usize × Bool) 49#usize
  list.taps_loop { start := 0#usize, «end» := 256#usize } c places

/-- [frazil::list::tapped]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.tapped_loop.body
  (row : Slice Std.U32) (places : Slice (Std.Usize × Bool))
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let (i, _) ← Slice.index_usize places b
    let x ← Slice.index_usize row i
    let (_, b1) ← Slice.index_usize places b
    let x1 ← if b1
             then ok (core.num.U32.wrapping_sub mldsa.ring.Q x)
             else ok x
    let i1 ← lift (UScalar.cast .U64 x1)
    let sum1 ← lift (core.num.U64.wrapping_add sum i1)
    ok (cont (iter1, sum1))

/-- [frazil::list::tapped]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.tapped_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U32)
  (places : Slice (Std.Usize × Bool)) (sum : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, sum1) => list.tapped_loop.body row places iter1 sum1)
    (iter, sum)

/-- [frazil::list::tapped]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.tapped
  (row : Slice Std.U32) (places : Slice (Std.Usize × Bool)) :
  Result Std.U64
  := do
  let i := Slice.len places
  list.tapped_loop { start := 0#usize, «end» := i } row places 0#u64

/-- [frazil::list::turn]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.turn_loop.body
  (points : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize points i
    let x ← mldsa.ring.mul weight i1
    let i2 ← i / 256#usize
    let i3 ← 512#usize * i2
    let i4 ← i % 256#usize
    let «at» ← i3 + i4
    let i5 ← mldsa.ring.sub 0#u32 x
    let out1 ← Slice.update out «at» i5
    let i6 ← «at» + 256#usize
    let s ← Slice.update out1 i6 x
    ok (cont (iter1, s))

/-- [frazil::list::turn]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.turn_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U32)
  (points : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, out1) => list.turn_loop.body points weight iter1 out1)
    (iter, out)

/-- [frazil::list::turn]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.turn
  (out : Slice Std.U32) (points : Slice Std.U32) (weight : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  list.turn_loop { start := 0#usize, «end» := i } out points weight

/-- [frazil::list::turns]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.turns_loop.body
  (i : Std.Usize) (lanes : Slice (alloc.vec.Vec Std.U32)) (p : profile.Profile)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i1 ← len * s
    let i2 ← s + 1#usize
    let i3 ← len * i2
    let (s1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i1, «end» := i3 }
    let v1 ← Slice.index_usize lanes s
    let s2 := alloc.vec.Vec.deref v1
    let i4 ← view.lane_weight p s i
    let s3 ← list.turn s1 s2 i4
    let v2 := index_mut_back s3
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [frazil::list::turns]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.turns_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (lanes : Slice (alloc.vec.Vec Std.U32)) (p : profile.Profile)
  (len : Std.Usize) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => list.turns_loop.body i lanes p len iter1 out1)
    (iter, out)

/-- [frazil::list::turns]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.turns
  (share : key.Share) (lanes : Slice (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i ← Array.index_usize profile.PLACES 0#usize
  let len ← 2#usize * i
  let i1 := Slice.len lanes
  let i2 ← len * i1
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i3 := Slice.len lanes
  list.turns_loop { start := 0#usize, «end» := i3 } share.me lanes
    share.group.profile len out

/-- [frazil::list::coin_wants]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.coin_wants_loop.body
  (all : Slice Std.Usize) (me : Std.Usize) (index : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (wants : alloc.vec.Vec sources.Want)
  (own : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    sources.Want) × Std.Usize) ((alloc.vec.Vec sources.Want) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (wants, own))
  | some i =>
    let i1 ← Slice.index_usize all i
    let block ← sources.coin_key index i1
    let i2 ← Slice.index_usize all i
    let own1 ← if i2 = me
               then ok (alloc.vec.Vec.len wants)
               else ok own
    let i3 ← Slice.index_usize all i
    let i4 ← 1#u32 <<< i3
    let wants1 ←
      alloc.vec.Vec.push wants ({ block, slot := 0#usize, owner := i4 } :
        sources.Want)
    let i5 ← block + 2#usize
    let wants2 ←
      alloc.vec.Vec.push wants1
        ({ block := i5, slot := 0#usize, owner := 0#u32 } : sources.Want)
    let i6 ← block + 4#usize
    let wants3 ←
      alloc.vec.Vec.push wants2
        ({ block := i6, slot := 0#usize, owner := 0#u32 } : sources.Want)
    ok (cont (iter1, wants3, own1))

/-- [frazil::list::coin_wants]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.coin_wants_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.Usize)
  (me : Std.Usize) (index : Std.Usize) (wants : alloc.vec.Vec sources.Want)
  (own : Std.Usize) :
  Result ((alloc.vec.Vec sources.Want) × Std.Usize)
  := do
  loop
    (fun (iter1, wants1, own1) => list.coin_wants_loop.body all me index iter1
      wants1 own1)
    (iter, wants, own)

/-- [frazil::list::coin_wants]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.coin_wants
  (all : Slice Std.Usize) (me : Std.Usize) (index : Std.Usize) :
  Result ((alloc.vec.Vec sources.Want) × Std.Usize)
  := do
  let «at» ← sources.coin index
  let i := Slice.len all
  let i1 ← 3#usize * i
  let i2 ← 2#usize + i1
  let wants := alloc.vec.Vec.with_capacity sources.Want i2
  let wants1 ←
    alloc.vec.Vec.push wants
      ({ block := «at», slot := 0#usize, owner := 0#u32 } : sources.Want)
  let i3 ← «at» + 2#usize
  let wants2 ←
    alloc.vec.Vec.push wants1 ({ block := i3, slot := 0#usize, owner := 0#u32 }
      : sources.Want)
  let i4 := Slice.len all
  list.coin_wants_loop { start := 0#usize, «end» := i4 } all me index wants2
    0#usize

/-- [frazil::list::pad_k]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.pad_k_loop.body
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

/-- [frazil::list::pad_k]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.pad_k_loop
  (iter : core.ops.range.Range Std.Usize) (s : mldsa.keccak.Stream)
  (terms : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  loop
    (fun (iter1, s1, terms1) => list.pad_k_loop.body iter1 s1 terms1)
    (iter, s, terms)

/-- [frazil::list::pad_k]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.pad_k
  (s : mldsa.keccak.Stream) (terms : Slice seed_engine.k.K) :
  Result (mldsa.keccak.Stream × (Slice seed_engine.k.K))
  := do
  let i := Slice.len terms
  list.pad_k_loop { start := 0#usize, «end» := i } s terms

/-- [frazil::list::pad_p]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.pad_p_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  (pads : Slice (mldsa.keccak.Stream × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × (Slice
    (mldsa.keccak.Stream × Bool))) (Std.U64 × (Slice (mldsa.keccak.Stream ×
    Bool))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, pads))
  | some o1 =>
    let ((s, b), index_mut_back) ← Slice.index_mut_usize pads o1
    let (pad, s1) ← seed_engine.large.draw s
    let pads1 := index_mut_back (s1, b)
    let (_, b1) ← Slice.index_usize pads1 o1
    if b1
    then let x1 ← seed_engine.large.add x pad
         ok (cont (iter1, x1, pads1))
    else let x1 ← seed_engine.large.sub x pad
         ok (cont (iter1, x1, pads1))

/-- [frazil::list::pad_p]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.pad_p_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.U64)
  (pads : Slice (mldsa.keccak.Stream × Bool)) :
  Result (Std.U64 × (Slice (mldsa.keccak.Stream × Bool)))
  := do
  loop
    (fun (iter1, x1, pads1) => list.pad_p_loop.body iter1 x1 pads1)
    (iter, x, pads)

/-- [frazil::list::pad_p]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.pad_p
  (x : Std.U64) (pads : Slice (mldsa.keccak.Stream × Bool)) :
  Result (Std.U64 × (Slice (mldsa.keccak.Stream × Bool)))
  := do
  let i := Slice.len pads
  list.pad_p_loop { start := 0#usize, «end» := i } x pads

/-- [frazil::list::pad_six]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.pad_six_loop.body
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.large.Six)
  (pads : Slice (mldsa.keccak.Stream × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.large.Six
    × (Slice (mldsa.keccak.Stream × Bool))) (seed_engine.large.Six × (Slice
    (mldsa.keccak.Stream × Bool))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, pads))
  | some o1 =>
    let ((s, b), index_mut_back) ← Slice.index_mut_usize pads o1
    let (pad, s1) ← seed_engine.large.Six.draw s
    let pads1 := index_mut_back (s1, b)
    let (_, b1) ← Slice.index_usize pads1 o1
    if b1
    then let x1 ← seed_engine.large.Six.plus x pad
         ok (cont (iter1, x1, pads1))
    else
      let x1 ← seed_engine.large.Six.minus x pad
      ok (cont (iter1, x1, pads1))

/-- [frazil::list::pad_six]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.pad_six_loop
  (iter : core.ops.range.Range Std.Usize) (x : seed_engine.large.Six)
  (pads : Slice (mldsa.keccak.Stream × Bool)) :
  Result (seed_engine.large.Six × (Slice (mldsa.keccak.Stream × Bool)))
  := do
  loop
    (fun (iter1, x1, pads1) => list.pad_six_loop.body iter1 x1 pads1)
    (iter, x, pads)

/-- [frazil::list::pad_six]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.pad_six
  (x : seed_engine.large.Six) (pads : Slice (mldsa.keccak.Stream × Bool)) :
  Result (seed_engine.large.Six × (Slice (mldsa.keccak.Stream × Bool)))
  := do
  let i := Slice.len pads
  list.pad_six_loop { start := 0#usize, «end» := i } x pads

/-- [frazil::list::{frazil::list::Signer}::new]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.new
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (second : Option (seed_engine.keys.Keys × fixed.Moved)) :
  Result list.Signer
  := do
  let layer ← key.layer keys share.group.kid
  let (second1, turns) ←
    match second with
    | none =>
      do
      let s := alloc.vec.Vec.deref share.lanes
      let turns1 ← list.turns share s
      ok (none, turns1)
    | some p =>
      do
      let (_, moved) := p
      let s := alloc.vec.Vec.deref moved.lanes
      let turns1 ← list.turns share s
      ok (second, turns1)
  let ot ← view.offsets share.group
  let o ← sealed.own share keys
  ok
    {
      share,
      keys,
      layer,
      table := ot,
      turns,
      second := second1,
      without := (0#u64, 0#u64),
      sealed := o
    }

/-- [frazil::list::{frazil::list::Signer}::seeds]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.seeds (self : list.Signer) : Result seed_engine.keys.Keys := do
  match self.second with
  | none => ok self.keys
  | some p => let (keys, _) := p
              ok keys

/-- [frazil::list::{frazil::list::Signer}::gamma]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.gamma (self : list.Signer) : Result (Slice Std.U64) := do
  match self.second with
  | none => ok (alloc.vec.Vec.deref self.share.gamma)
  | some p => let (_, moved) := p
              ok (alloc.vec.Vec.deref moved.gamma)

/-- [frazil::list::{frazil::list::Signer}::tags]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.tags (self : list.Signer) : Result Bool := do
  let b ← sealed.Profile.sealed self.share.group.profile
  if b
  then let i ← rule.TAGS
       list.Signer.holds self i
  else ok false

/-- [frazil::list::{frazil::list::Signer}::weight]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.weight
  (self : list.Signer) (signers : Std.U32) (slot : Std.Usize) :
  Result seed_engine.k.K
  := do
  let s ← profile.Profile.small self.share.group.profile
  let s1 ← profile.Profile.small self.share.group.profile
  let i ← profile.Profile.slot self.share.group.profile slot
  let i1 ← seed_engine.small.Small.lagrange_at s1 signers self.share.me i
  seed_engine.k.K.embed s i1

/-- [frazil::list::{frazil::list::Signer}::rank]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.rank
  (self : list.Signer) (signers : Std.U32) : Result Std.Usize := do
  let i ← 1#u32 <<< self.share.me
  let i1 ← i - 1#u32
  let i2 ← lift (signers &&& i1)
  let i3 ← core.num.U32.count_ones i2
  ok (UScalar.cast .Usize i3)

/-- [frazil::list::{frazil::list::Signer}::number]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.number
  (self : list.Signer) (pick : moulin_core.pick.Pick) (ready : stock.Ready)
  (kit : items.Kit) :
  Result Std.U64
  := do
  let i ← rule.GAMMA
  let b ← list.Signer.holds self i
  let i1 ← if b
           then ok profile.GAMMA
           else ok 0#usize
  let weights ← list.on_gamma pick.cc i1
  let m ← profile.Profile.modulus self.share.group.profile
  let b1 ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq self.share.group.profile.form
      profile.Form.Three
  let (ready1, part) ←
    if b1
    then
      do
      let s ← lift (Array.to_slice weights)
      let s1 ← list.Signer.gamma self
      let part1 ← list.weighed s s1 m
      ok (ready, part1)
    else
      do
      let s ← lift (Array.to_slice weights)
      let s1 := alloc.vec.Vec.deref ready.data.gamma
      let part1 ← list.weighed s s1 m
      ok (ready, part1)
  let s ← lift (Array.to_slice pick.c)
  let s1 := alloc.vec.Vec.deref ready1.data.u
  let i2 ← list.weighed s s1 m
  let i3 ← lift (core.num.U64.wrapping_add i2 part)
  let i4 ← lift (core.num.U64.wrapping_add i3 kit.mask)
  list.modulo i4 m

/-- [frazil::list::{frazil::list::Signer}::response]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.Signer.response_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (places : alloc.vec.Vec (Std.Usize × Bool)) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64))) (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← i % lanes
    let i2 ← 5#usize * i1
    let i3 ← i / 256#usize
    let i4 ← i2 + i3
    let i5 ← 512#usize * i4
    let i6 ← i % 256#usize
    let i7 ← i5 + i6
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i7 }
    let s1 := alloc.vec.Vec.deref places
    let sum ← list.tapped s s1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i8 ← i / lanes
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v1 i8
    let i10 ← lift (core.num.U64.wrapping_add i9 sum)
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i11 ← i / lanes
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v2 i11
    let v3 := index_mut_back i10
    let sums1 := deref_mut_back v3
    ok (cont (iter1, sums1))

/-- [frazil::list::{frazil::list::Signer}::response]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.Signer.response_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (places : alloc.vec.Vec (Std.Usize × Bool)) (lanes : Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, sums1) => list.Signer.response_loop0.body z places lanes iter1
      sums1)
    (iter, sums)

/-- [frazil::list::{frazil::list::Signer}::response]: loop body 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.Signer.response_loop1.body
  (ready : stock.Ready) (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some t =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v t
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        ready.data.packed t
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← lift (core.num.U64.wrapping_add i i2)
    let i4 ← mldsa.ring.reduce i3
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 t
    let v2 := index_mut_back i4
    let z1 := deref_mut_back v2
    ok (cont (iter1, z1))

/-- [frazil::list::{frazil::list::Signer}::response]: loop 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.Signer.response_loop1
  (iter : core.ops.range.Range Std.Usize) (ready : stock.Ready)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, z1) => list.Signer.response_loop1.body ready sums iter1 z1)
    (iter, z)

/-- [frazil::list::{frazil::list::Signer}::response]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.response
  (self : list.Signer) (pick : moulin_core.pick.Pick) (ready : stock.Ready)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let places ← list.taps pick.c
  let lanes ← profile.Profile.lanes self.share.group.profile
  let i ← profile.Profile.bundles self.share.group.profile
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← profile.Profile.bundles self.share.group.profile
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let i2 ← Array.index_usize profile.PLACES 0#usize
  let sums1 ←
    list.Signer.response_loop0 { start := 0#usize, «end» := i2 } self.turns
      places lanes sums
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let i3 := alloc.vec.Vec.len v2
  let z1 ←
    list.Signer.response_loop1 { start := 0#usize, «end» := i3 } ready sums1 z
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z1
  let s := alloc.vec.Vec.deref v3
  seed_engine.wire.put_values out s 23#usize

/-- [frazil::list::{frazil::list::Signer}::pad]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.Signer.pad
  (self : list.Signer) (d : Array Std.U8 64#usize) (p : (Std.U8 × Std.U8))
  (l : Std.Usize) :
  Result (mldsa.keccak.Stream × Bool)
  := do
  let (kind, «at») := p
  let tail ←
    if self.share.me < l
    then
      do
      let i ← lift (UScalar.cast .U8 self.share.me)
      let i1 ← lift (UScalar.cast .U8 l)
      ok (Array.make 4#usize [ kind, «at», i, i1 ] : Array Std.U8 4#usize)
    else
      do
      let i ← lift (UScalar.cast .U8 l)
      let i1 ← lift (UScalar.cast .U8 self.share.me)
      ok (Array.make 4#usize [ kind, «at», i, i1 ] : Array Std.U8 4#usize)
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) self.layer
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) v l
  let s ← lift (Array.to_slice self.share.group.kid)
  let s1 ← lift (Array.to_slice d)
  let s2 ← lift (Array.to_slice tail)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let s4 ← seed_engine.hash.prf a (Rust.toStr "frazil/pad") s3
  ok (s4, decide (self.share.me < l))

/-- [frazil::list::{frazil::list::List}::pads]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.pads_loop.body
  (g : key.Group) (i : Std.Usize) (a : Array Std.U8 32#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (k : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (kind : Std.U8) (others : alloc.vec.Vec Std.Usize)
  (d : Array Std.U8 64#usize) («at» : Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (mldsa.keccak.Stream × Bool))) (alloc.vec.Vec (mldsa.keccak.Stream ×
    Bool)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done out)
  | some o3 =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o3
    let p1 ←
      list.Signer.pad
        {
          share :=
            {
              group := g,
              me := i,
              own := a,
              lanes := v,
              ring := v1,
              gamma := v2,
              keys := a1
            },
          keys := k,
          layer := z,
          table := ot,
          turns := z1,
          second := o,
          without := p,
          sealed := o1
        } d (kind, «at») i1
    let out1 ← alloc.vec.Vec.push out p1
    ok (cont (iter1, out1))

/-- [frazil::list::{frazil::list::List}::pads]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.pads_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group) (i : Std.Usize)
  (a : Array Std.U8 32#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v2 : alloc.vec.Vec Std.U64)
  (a1 : Array Std.U8 64#usize) (k : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (kind : Std.U8) (others : alloc.vec.Vec Std.Usize)
  (d : Array Std.U8 64#usize) («at» : Std.U8)
  (out : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) :
  Result (alloc.vec.Vec (mldsa.keccak.Stream × Bool))
  := do
  loop
    (fun (iter1, out1) => list.List.pads_loop.body g i a v v1 v2 a1 k z ot z1 o
      p o1 kind others d «at» iter1 out1)
    (iter, out)

/-- [frazil::list::{frazil::list::List}::pads]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.pads
  (self : list.List) (signer : list.Signer) (p : (Std.U8 × Std.Usize)) :
  Result (alloc.vec.Vec (mldsa.keccak.Stream × Bool))
  := do
  let (kind, position) := p
  let i ← 1#u32 <<< signer.share.me
  let i1 ← lift (~~~ i)
  let i2 ← lift (self.signers &&& i1)
  let others ← seed_engine.program.members i2
  let i3 ← rule.DIGEST
  let b ← list.Signer.holds signer i3
  let d ←
    if b
    then ok self.d
    else
      do
      let i4 ← lift (UScalar.cast .U8 self.steps)
      ok (Array.repeat 64#usize i4)
  let i4 ← lift (UScalar.cast .U8 position)
  let i5 ← rule.POSITION
  let b1 ← list.Signer.holds signer i5
  let i6 ← lift (UScalar.cast_fromBool .U8 b1)
  let «at» ← i4 * i6
  let i7 := alloc.vec.Vec.len others
  let out := alloc.vec.Vec.with_capacity (mldsa.keccak.Stream × Bool) i7
  let i8 := alloc.vec.Vec.len others
  list.List.pads_loop { start := 0#usize, «end» := i8 } signer.share.group
    signer.share.me signer.share.own signer.share.lanes signer.share.ring
    signer.share.gamma signer.share.keys signer.keys signer.layer signer.table
    signer.turns signer.second signer.without signer.sealed kind others d «at»
    out

/-- [frazil::list::{frazil::list::List}::put_k]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.put_k_loop0.body
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.k.K)
  (pads : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K) × (alloc.vec.Vec (mldsa.keccak.Stream × Bool))) (Slice
    seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some o1 =>
    let ((s, b), index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (mldsa.keccak.Stream × Bool)) pads o1
    let (s1, terms1) ← list.pad_k s terms
    let pads1 := index_mut_back (s1, b)
    ok (cont (iter1, terms1, pads1))

/-- [frazil::list::{frazil::list::List}::put_k]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.put_k_loop0
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.k.K)
  (pads : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1, pads1) => list.List.put_k_loop0.body iter1 terms1
      pads1)
    (iter, terms, pads)

/-- [frazil::list::{frazil::list::List}::put_k]: loop body 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.put_k_loop1.body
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

/-- [frazil::list::{frazil::list::List}::put_k]: loop 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.put_k_loop1
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.k.K)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => list.List.put_k_loop1.body terms iter1 out1)
    (iter, out)

/-- [frazil::list::{frazil::list::List}::put_k]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.put_k
  (self : list.List) (signer : list.Signer) (label : (Std.U8 × Std.Usize))
  (terms : Slice seed_engine.k.K) (out : alloc.vec.Vec Std.U8) :
  Result ((Slice seed_engine.k.K) × (alloc.vec.Vec Std.U8))
  := do
  let pads ← list.List.pads self signer label
  let i := alloc.vec.Vec.len pads
  let terms1 ←
    list.List.put_k_loop0 { start := 0#usize, «end» := i } terms pads
  let i1 := Slice.len terms1
  let out1 ← list.List.put_k_loop1 { start := 0#usize, «end» := i1 } terms1 out
  let terms2 ←
    Slice.Insts.ZeroizeZeroize.zeroize
      seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes terms1
  ok (terms2, out1)

/-- [frazil::list::{frazil::list::List}::start]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.start
  (signer : list.Signer) (t : (Std.U32 × (Array Std.U8 64#usize) × Bool))
  (p : (view.Name × (Array Std.U8 64#usize)))
  (positions : alloc.vec.Vec (view.Name × view.Name))
  (digests : Slice ((Array Std.U8 64#usize) × view.Name))
  (out : alloc.vec.Vec Std.U8) (index : Bool) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let (signers, mu, unapproved) := t
  let (coin, rid) := p
  let v ← seed_engine.program.members signers
  let s := alloc.vec.Vec.deref v
  let (wants, own) ← list.coin_wants s signer.share.me coin.index
  let k ← list.Signer.seeds signer
  let s1 := alloc.vec.Vec.deref wants
  let s2 ← lift (Array.to_slice (Std.Array.empty sources.Want))
  let (i, _) := signer.without
  let drawn ← sources.expand_under k rid s1 s2 i
  let first ← view.list signer.share.group signers mu coin digests
  let v1 := alloc.vec.Vec.with_capacity Std.U8 32#usize
  let key1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let b : Bool ←
    if index
    then do
         let i1 ← rule.FORM
         list.Signer.holds signer i1
    else ok false
  let first1 ← view.formed signer.share.group.profile first b
  let i1 ← rule.HIDDEN_COIN
  let b1 ← list.Signer.holds signer i1
  let drawn1 ←
    if b1
    then ok drawn
    else
      do
      let k1 ← seed_engine.k.K.node coin.index
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seed_engine.k.K) drawn.k 0#usize
      let v2 := index_mut_back k1
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          seed_engine.k.K) v2 1#usize
      let v3 := index_mut_back1 seed_engine.k.K.ONE
      ok { drawn with k := v3 }
  let b2 ← list.Signer.holds signer rule.COIN_KEY
  let (drawn2, key2) ←
    if b2
    then
      do
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.k.K) drawn1.own_k own
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) key1
      let v3 ← seed_engine.k.K.encode k1 v2
      let key3 := deref_mut_back v3
      ok (drawn1, key3)
    else ok (drawn1, key1)
  let b3 ← list.Signer.tags signer
  let key3 ←
    if b3
    then
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key2
    else ok key2
  let n := alloc.vec.Vec.len positions
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) key3
  let s3 := alloc.vec.Vec.deref v2
  let a ← view.chain first1 signer.share.me s3
  let (v3, _) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault seed_engine.k.K)
      drawn2.k
  let v4 := alloc.vec.Vec.with_capacity moulin_core.pick.Pick n
  let v5 := alloc.vec.Vec.with_capacity Std.U64 n
  let v6 := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) n
  let k1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      drawn2.own_k own
  let v7 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) n
  let weight ← list.Signer.weight signer signers 0#usize
  let k2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      v3 0#usize
  let k3 ← seed_engine.k.K.times k2 weight
  let k4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      v3 1#usize
  let k5 ← seed_engine.k.K.times k4 weight
  let out1 ← alloc.vec.Vec.reserve Global out 64#usize
  let (s4, _) ← lift (Array.to_slice_mut (Array.make 2#usize [ k3, k5 ]))
  let (_, out2) ←
    list.List.put_k
      {
        coin,
        positions,
        signers,
        mu,
        first := first1,
        d := first1,
        steps := 0#usize,
        chain := a,
        points := v3,
        shown := (alloc.vec.Vec.new Std.U8),
        picks := v4,
        numbers := v5,
        accept := v6,
        unapproved,
        own := k1,
        index,
        rests := v7
      } signer (list.COIN, 0#usize) s4 out1
  ok
    ({
       coin,
       positions,
       signers,
       mu,
       first := first1,
       d := first1,
       steps := 0#usize,
       chain := a,
       points := v3,
       shown := (alloc.vec.Vec.new Std.U8),
       picks := v4,
       numbers := v5,
       accept := v6,
       unapproved,
       own := k1,
       index,
       rests := v7
     }, out2)

/-- [frazil::list::{frazil::list::List}::waiting]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.waiting (self : list.List) : Result (Option list.Waiting) := do
  if self.unapproved
  then
    ok (some
      {
        list := self.first,
        mu := self.mu,
        signers := self.signers,
        coin := self.coin
      })
  else ok none

/-- [frazil::list::{frazil::list::List}::named]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.named
  (self : list.List) (list1 : Array Std.U8 64#usize) : Result Bool := do
  core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.first list1

/-- [frazil::list::{frazil::list::List}::approve]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.approve
  (self : list.List) (signer : list.Signer) (list1 : Array Std.U8 64#usize)
  (signers : Std.U32) (mu : Array Std.U8 64#usize) :
  Result (Bool × list.List)
  := do
  let b ← list.List.named self list1
  let i ← rule.APPROVED_LIST
  let b1 ← list.Signer.holds signer i
  let b2 ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.mu mu
  let i1 ← rule.APPROVED_MESSAGE
  let b3 ← list.Signer.holds signer i1
  ok (((self.unapproved && (b || (¬ b1))) && (b2 || (¬ b3))) && (self.signers =
    signers),
    {
      self
        with
        unapproved :=
          (self.unapproved
            &&
            (¬
            (((self.unapproved
            &&
            (b
            ||
            (¬
            b1)))
            &&
            (b2
            ||
            (¬
            b3)))
            &&
            (self.signers
            =
            signers))))
    })

/-- [frazil::list::{frazil::list::List}::due]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.due
  (self : list.List) (p : profile.Profile) (count : Std.Usize) :
  Result Std.Usize
  := do
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Three
  if b
  then
    let i := alloc.vec.Vec.len self.picks
    let i1 := alloc.vec.Vec.len self.accept
    i - i1
  else ok count

/-- [frazil::list::{frazil::list::List}::holds_back]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.holds_back
  (self : list.List) (signer : list.Signer) (count : Std.Usize) :
  Result Bool
  := do
  if self.unapproved
  then
    let i ← list.List.due self signer.share.group.profile count
    if i > 0#usize
    then let i1 ← rule.APPROVAL
         list.Signer.holds signer i1
    else ok false
  else ok false

/-- [frazil::list::{frazil::list::List}::told]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.told
  (self : list.List) (count : Std.Usize) (reply : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) seed_engine.Abort)
  := do
  let «from» := alloc.vec.Vec.len self.picks
  let sent := alloc.vec.Vec.len self.accept
  let expected ←
    if self.steps = 0#usize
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
        if self.steps = 0#usize
        then ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U64))
        else let i5 ← «from» - sent
             seed_engine.large.take reply i5

/-- [frazil::list::{frazil::list::List}::fits]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.fits
  (self : list.List) (count : Std.Usize) (reply : Slice Std.U8) :
  Result Bool
  := do
  let r ← list.List.told self count reply
  core.result.Result.is_ok r

/-- [frazil::list::{frazil::list::List}::lock]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.lock
  (self : list.List) (signer : list.Signer) (i : Std.Usize)
  (key1 : Slice Std.U8) (bytes : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let b ← sealed.Profile.sealed signer.share.group.profile
  let (_, n) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) self.positions i
  sealed.lock (b, n) self.d (i, signer.share.me) key1 bytes

/-- [frazil::list::{frazil::list::List}::seal]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.seal
  (self : list.List) (signer : list.Signer) (ready : stock.Ready)
  (p : ((Slice Std.U8) × (Slice Std.U8))) (start : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let (reject, accept) := p
  let i := alloc.vec.Vec.len self.accept
  let «at» := alloc.vec.Vec.len out
  let kept := Array.repeat 64#usize 0#u8
  let out1 ← list.levers.List.put_zeros self signer out
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.pick.Pick) self.picks i
  let out2 ← list.Signer.response signer p1 ready out1
  let (s, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) out2 { start := «at» }
  let s1 ← list.List.lock self signer i accept s
  let out3 := index_mut_back s1
  let (s2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) out3 { start }
  let s3 ← view.wrap self.d i self.chain s2
  let out4 := index_mut_back1 s3
  let (self1, out5) ← list.levers.List.keep_rest self signer (start, «at») out4
  let i1 ← rule.REJECT_KEY
  let b ← list.Signer.holds signer i1
  let len ← if b
            then ok (Slice.len reject)
            else ok 0#usize
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) reject { «end» := len }
  let a ← view.rejected self1.chain s4
  let i2 := Slice.len accept
  let (s5, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) kept
      { «end» := i2 }
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 accept
  let kept1 := index_mut_back2 s6
  let v ← alloc.vec.Vec.push self1.accept kept1
  ok ({ self1 with chain := a, accept := v }, out5)

/-- [frazil::list::{frazil::list::List}::body]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.body
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (x : list.Seeds) (p : ((Array seed_engine.k.K 8#usize) × Std.U64))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let (z, told) := p
  let i := alloc.vec.Vec.len self.accept
  let start := alloc.vec.Vec.len out
  let (n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) self.positions i
  let o ← stock.Stock.attempt stock1 n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
  | some p1 =>
    let (ready, _) := p1
    let (_, n1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        view.Name)) self.positions i
    let o1 ← stock.Stock.kit stock1 n1
    match o1 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
    | some p2 =>
      let ((k, _), _) := p2
      let i1 ← profile.Profile.first_cell signer.share.group.profile told
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
          k.bits i1
      let k1 ← list.embed z i2
      let bit ←
        zeroize.Zeroizing.new (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k1
      let k2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) bit
      let k3 ← list.Signer.weight signer self.signers k.slot
      let terms ← list.Seeds.terms x k2 k3 signer.share.group.profile.t
      let (s, _) ← lift (alloc.vec.Vec.deref_mut terms)
      let (_, out1) ← list.List.put_k self signer (list.BODY, i) s out
      let v := alloc.vec.Vec.with_capacity Std.U8 64#usize
      let keys ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let k4 ← Array.index_usize x.own 0#usize
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys
      let v2 ← seed_engine.k.K.encode k4 v1
      let k5 ← Array.index_usize x.own 0#usize
      let k6 ← Array.index_usize x.own 1#usize
      let k7 ← seed_engine.k.K.plus k5 k6
      let keys1 := deref_mut_back v2
      let (v3, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys1
      let v4 ← seed_engine.k.K.encode k7 v3
      let keys2 := deref_mut_back1 v4
      let v5 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys2
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v5 { «end» := 32#usize }
      let v6 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) keys2
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          Std.U8) v6 { start := 32#usize }
      let (self1, out2) ← list.List.seal self signer ready (s1, s2) start out1
      ok (core.result.Result.Ok (), self1, out2)

/-- [frazil::list::{frazil::list::List}::guarded]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.guarded_loop.body
  (v : alloc.vec.Vec Std.U64) (seeds : Slice list.Seeds) (told : Slice Std.U64)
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
    let i3 ← Slice.index_usize told i
    let gap ← seed_engine.large.sub i2 i3
    let s ← Slice.index_usize seeds i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.large.Six) s.blinds g
    let s2 ← seed_engine.large.Six.scale s1 gap
    let term1 ← seed_engine.large.Six.plus term s2
    ok (cont (iter1, term1))

/-- [frazil::list::{frazil::list::List}::guarded]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.guarded_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (seeds : Slice list.Seeds) (told : Slice Std.U64) (g : Std.Usize)
  («from» : Std.Usize) (term : seed_engine.large.Six) :
  Result seed_engine.large.Six
  := do
  loop
    (fun (iter1, term1) => list.List.guarded_loop.body v seeds told g «from»
      iter1 term1)
    (iter, term)

/-- [frazil::list::{frazil::list::List}::guarded]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.guarded
  (self : list.List) (seeds : Slice list.Seeds) (told : Slice Std.U64)
  (g : Std.Usize) (keepers : Std.Usize) :
  Result seed_engine.large.Six
  := do
  let «from» := alloc.vec.Vec.len self.accept
  let s ← Slice.index_usize seeds 0#usize
  let i ← keepers + g
  let term ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.large.Six) s.blinds i
  let i1 := Slice.len told
  list.List.guarded_loop { start := 0#usize, «end» := i1 } self.numbers seeds
    told g «from» term

/-- [frazil::list::{frazil::list::List}::keepers]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.keepers_loop.body
  (n : view.Name) (v : alloc.vec.Vec (view.Name × view.Name)) (i : Std.U32)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec seed_engine.k.K) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec moulin_core.pick.Pick) (v4 : alloc.vec.Vec Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (b : Bool) (k : seed_engine.k.K)
  (b1 : Bool) (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (seeds : Slice list.Seeds) (told : Slice Std.U64) (f : Std.Usize)
  (weight : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (pads : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (mldsa.keccak.Stream × Bool))) (alloc.vec.Vec
    Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i2 ← f + 1#usize
    let s ←
      list.List.guarded
        {
          coin := n,
          positions := v,
          signers := i,
          mu := a,
          first := a1,
          d := a2,
          steps := i1,
          chain := a3,
          points := v1,
          shown := v2,
          picks := v3,
          numbers := v4,
          accept := v5,
          unapproved := b,
          own := k,
          index := b1,
          rests := v6
        } seeds told g i2
    let s1 ← seed_engine.large.Six.scale s weight
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pads)
    let (s3, s4) ← list.pad_six s1 s2
    let out1 ← seed_engine.large.Six.encode s3 out
    let pads1 := deref_mut_back s4
    ok (cont (iter1, out1, pads1))

/-- [frazil::list::{frazil::list::List}::keepers]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.keepers_loop
  (iter : core.ops.range.Range Std.Usize) (n : view.Name)
  (v : alloc.vec.Vec (view.Name × view.Name)) (i : Std.U32)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec seed_engine.k.K) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec moulin_core.pick.Pick) (v4 : alloc.vec.Vec Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (b : Bool) (k : seed_engine.k.K)
  (b1 : Bool) (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (seeds : Slice list.Seeds) (told : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) (f : Std.Usize) (weight : Std.U64)
  (pads : alloc.vec.Vec (mldsa.keccak.Stream × Bool)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, pads1) => list.List.keepers_loop.body n v i a a1 a2 i1
      a3 v1 v2 v3 v4 v5 b k b1 v6 seeds told f weight iter1 out1 pads1)
    (iter, out, pads)

/-- [frazil::list::{frazil::list::List}::keepers]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.keepers
  (self : list.List) (signer : list.Signer) (seeds : Slice list.Seeds)
  (told : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result (list.List × (alloc.vec.Vec Std.U8))
  := do
  let f ← profile.Profile.impl.late signer.share.group.profile
  let weight ← seed_engine.large.lagrange self.signers signer.share.me
  let i := alloc.vec.Vec.len self.accept
  let pads ← list.List.pads self signer (list.KEEPERS, i)
  let i1 ← f + 1#usize
  let out1 ←
    list.List.keepers_loop { start := 0#usize, «end» := i1 } self.coin
      self.positions self.signers self.mu self.first self.d self.steps
      self.chain self.points self.shown self.picks self.numbers self.accept
      self.unapproved self.own self.index self.rests seeds told out f weight
      pads
  let i2 ← list.Signer.rank signer self.signers
  if i2 <= f
  then
    let v := alloc.vec.Vec.with_capacity Std.U8 64#usize
    let key1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i3 ← rule.KEEPER_KEY
    let b ← list.Signer.holds signer i3
    let key2 ←
      if b
      then
        do
        let s ← Slice.index_usize seeds 0#usize
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key1
        let v2 ← seed_engine.large.Six.encode s.own_key v1
        ok (deref_mut_back v2)
      else ok key1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key2
    let s := alloc.vec.Vec.deref v1
    let a ← view.kept self.chain s
    ok ({ self with chain := a }, out1)
  else ok (self, out1)

/-- [frazil::list::waits]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.waits
  (stock1 : stock.Stock) («name» : view.Name) (batch1 : Array Std.U8 64#usize)
  (done1 : Bool) :
  Result (Option Std.Usize)
  := do
  let o ← stock.Stock.kit stock1 «name»
  match o with
  | none => ok none
  | some p =>
    let (kit, _) := p
    if done1
    then ok none
    else
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 «name».batch
          batch1
      if b
      then let (k, _) := kit
           ok (some k.slot)
      else ok none

/-- [frazil::list::{frazil::list::List}::pass]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.pass_loop.body
  (v : alloc.vec.Vec (view.Name × view.Name)) (stock1 : stock.Stock)
  (p : profile.Profile) («from» : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (held : stock.Held) (iter : core.ops.range.Range Std.Usize)
  (done1 : Slice Bool) (pass : list.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Bool) ×
    list.Pass) ((Slice Bool) × stock.Held × list.Pass))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (done1, held, pass))
  | some i =>
    let i1 ← «from» + i
    let (_, «name») ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        view.Name)) v i1
    let b ← Slice.index_usize done1 i
    let o1 ← list.waits stock1 «name» held.digest b
    match o1 with
    | none => ok (cont (iter1, done1, pass))
    | some slot =>
      let s := alloc.vec.Vec.deref all
      let i2 ← profile.Profile.impl.late p
      let i3 ← i2 + 1#usize
      let pass1 ← list.Pass.add pass s i3 i («name».index, slot)
      let s1 ← Slice.update done1 i true
      ok (cont (iter1, s1, pass1))

/-- [frazil::list::{frazil::list::List}::pass]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.pass_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (view.Name × view.Name)) (stock1 : stock.Stock)
  (done1 : Slice Bool) (p : profile.Profile) («from» : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (held : stock.Held) (pass : list.Pass) :
  Result ((Slice Bool) × stock.Held × list.Pass)
  := do
  loop
    (fun (iter1, done2, pass1) => list.List.pass_loop.body v stock1 p «from»
      all held iter1 done2 pass1)
    (iter, done1, pass)

/-- [frazil::list::{frazil::list::List}::pass]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.pass
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (first : Std.Usize) (done1 : Slice Bool) (out : Slice list.Seeds) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Bool) × (Slice
    list.Seeds))
  := do
  let «from» := alloc.vec.Vec.len self.accept
  let all ← seed_engine.program.members self.signers
  let i ← «from» + first
  let (_, n) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) self.positions i
  let o ← stock.Stock.kit stock1 n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, done1, out)
  | some p =>
    let (_, held) := p
    let i1 := Slice.len done1
    let (done2, held1, pass) ←
      list.List.pass_loop { start := first, «end» := i1 } self.positions stock1
        done1 signer.share.group.profile «from» all held
        {
          over_k := (alloc.vec.Vec.new sources.Want),
          over_p := (alloc.vec.Vec.new sources.Want),
          these := (alloc.vec.Vec.new Std.Usize)
        }
    let b ← alloc.vec.Vec.is_empty Global pass.these
    if b
    then ok (core.result.Result.Ok (), done2, out)
    else
      let k ← list.Signer.seeds signer
      let s := alloc.vec.Vec.deref pass.over_k
      let s1 := alloc.vec.Vec.deref pass.over_p
      let (i2, _) := signer.without
      let drawn ← sources.expand_under k held1.rid s s1 i2
      let i3 ← list.Signer.rank signer self.signers
      let out1 ← list.Pass.hand pass signer.share.group.profile drawn i3 out
      ok (core.result.Result.Ok (), done2, out1)

/-- [frazil::list::{frazil::list::List}::seeds]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.seeds_loop0.body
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

/-- [frazil::list::{frazil::list::List}::seeds]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.seeds_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec list.Seeds) :
  Result (alloc.vec.Vec list.Seeds)
  := do
  loop
    (fun (iter1, out1) => list.List.seeds_loop0.body iter1 out1)
    (iter, out)

/-- [frazil::list::{frazil::list::List}::seeds]: loop body 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.seeds_loop1.body
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec list.Seeds)
  (done1 : alloc.vec.Vec Bool)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    list.Seeds) × (alloc.vec.Vec Bool) × (core.result.Result Unit
    seed_engine.Abort)) ((alloc.vec.Vec list.Seeds) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, result))
  | some first =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut done1)
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out)
      let (result1, s2, s3) ← list.List.pass self signer stock1 first s s1
      let out1 := deref_mut_back1 s3
      let done2 := deref_mut_back s2
      ok (cont (iter1, out1, done2, result1))
    else ok (cont (iter1, out, done1, result))

/-- [frazil::list::{frazil::list::List}::seeds]: loop 1:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.seeds_loop1
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (signer : list.Signer) (stock1 : stock.Stock)
  (out : alloc.vec.Vec list.Seeds) (done1 : alloc.vec.Vec Bool)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec list.Seeds) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, out1, done2, result1) => list.List.seeds_loop1.body self
      signer stock1 iter1 out1 done2 result1)
    (iter, out, done1, result)

/-- [frazil::list::{frazil::list::List}::seeds]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.seeds
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec list.Seeds) seed_engine.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity list.Seeds count
  let done1 ← alloc.vec.from_elem core.clone.CloneBool false count
  let out1 ← list.List.seeds_loop0 { start := 0#usize, «end» := count } out
  let (out2, result) ←
    list.List.seeds_loop1 { start := 0#usize, «end» := count } self signer
      stock1 out1 done1 (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch result
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok out2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec list.Seeds) (core.convert.FromSame seed_engine.Abort)
      residual

/-- [frazil::list::{frazil::list::List}::release]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.release_loop.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize) (i : Std.Usize)
  (a5 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (a6 : Array Std.U8 64#usize) (k : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p1 : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (stock1 : stock.Stock) (told : Slice Std.U64)
  (seeds : alloc.vec.Vec list.Seeds) (z2 : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (out : alloc.vec.Vec Std.U8)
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
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Seeds)
          seeds i1
      let i2 ← Slice.index_usize told i1
      let (result1, self1, out1) ←
        list.List.body self
          {
            share :=
              {
                group :=
                  {
                    profile := p,
                    holders := a,
                    setup := a1,
                    kid := a2,
                    pk := v,
                    t := a3,
                    a := m,
                    tr := a4
                  },
                me := i,
                own := a5,
                lanes := v1,
                ring := v2,
                gamma := v3,
                keys := a6
              },
            keys := k,
            layer := z,
            table := ot,
            turns := z1,
            second := o,
            without := p1,
            sealed := o1
          } stock1 s (z2, i2) out
      ok (cont (iter1, self1, out1, result1))
    else ok (cont (iter1, self, out, result))

/-- [frazil::list::{frazil::list::List}::release]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.release_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a4 : Array Std.U8 64#usize) (i : Std.Usize)
  (a5 : Array Std.U8 32#usize) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v2 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v3 : alloc.vec.Vec Std.U64)
  (a6 : Array Std.U8 64#usize) (k : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p1 : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (stock1 : stock.Stock) (told : Slice Std.U64)
  (out : alloc.vec.Vec Std.U8) (seeds : alloc.vec.Vec list.Seeds)
  (z2 : Array seed_engine.k.K 8#usize)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1, result1) => list.List.release_loop.body p a a1 a2
      v a3 m a4 i a5 v1 v2 v3 a6 k z ot z1 o p1 o1 stock1 told seeds z2 iter1
      self1 out1 result1)
    (iter, self, out, result)

/-- [frazil::list::{frazil::list::List}::release]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.release
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (told : Slice Std.U64) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len told
  let r ← list.List.seeds self signer stock1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let (self1, out1) ← list.List.keepers self signer s told out
    let s1 ← profile.Profile.small signer.share.group.profile
    let z ← seed_engine.k.K.powers s1
    let i1 := Slice.len told
    list.List.release_loop { start := 0#usize, «end» := i1 } self1
      signer.share.group.profile signer.share.group.holders
      signer.share.group.setup signer.share.group.kid signer.share.group.pk
      signer.share.group.t signer.share.group.a signer.share.group.tr
      signer.share.me signer.share.own signer.share.lanes signer.share.ring
      signer.share.gamma signer.share.keys signer.keys signer.layer
      signer.table signer.turns signer.second signer.without signer.sealed
      stock1 told out1 val z (core.result.Result.Ok ())
  | core.ops.control_flow.ControlFlow.Break residual =>
    let result ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (result, self, out)

/-- [frazil::list::{frazil::list::List}::answer_at]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.answer_at
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (i : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let («name», _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) self.positions i
  let start := alloc.vec.Vec.len out
  let o ← stock.Stock.attempt stock1 «name»
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, out)
  | some p =>
    let (ready, held) := p
    let garblers ←
      profile.Profile.garblers signer.share.group.profile held.turn
        «name».index
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.numbers i
    let pads ← list.List.pads self signer (list.BODY, i)
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) held.steps
    let s := alloc.vec.Vec.deref v1
    let (s1, _) ← lift (alloc.vec.Vec.deref_mut pads)
    let (_, out1) ←
      garble.terms signer.share.group.profile signer.share.me (ready.data, s)
        { signers := self.signers, garblers, v } s1 out
    let a ← Array.index_usize ready.keys 0#usize
    let s2 ← lift (Array.to_slice a)
    let a1 ← Array.index_usize ready.keys 1#usize
    let s3 ← lift (Array.to_slice a1)
    let (self1, out2) ← list.List.seal self signer ready (s2, s3) start out1
    ok (core.result.Result.Ok (), self1, out2)

/-- [frazil::list::{frazil::list::List}::answer]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.answer_loop.body
  (signer : list.Signer) (stock1 : stock.Stock)
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (out : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × list.List ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit seed_engine.Abort))
    ((core.result.Result Unit seed_engine.Abort) × list.List × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (result, self, out))
  | some i =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (result1, self1, out1) ← list.List.answer_at self signer stock1 i out
      ok (cont (iter1, self1, out1, result1))
    else ok (cont (iter1, self, out, result))

/-- [frazil::list::{frazil::list::List}::answer]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.answer_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (signer : list.Signer) (stock1 : stock.Stock) (out : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, out1, result1) => list.List.answer_loop.body signer
      stock1 iter1 self1 out1 result1)
    (iter, self, out, result)

/-- [frazil::list::{frazil::list::List}::answer]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.answer
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len self.accept
  let i1 := alloc.vec.Vec.len self.picks
  list.List.answer_loop { start := i, «end» := i1 } self signer stock1 out
    (core.result.Result.Ok ())

/-- [frazil::list::{frazil::list::List}::start_chain]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.start_chain_loop.body
  (a : Array Std.U8 64#usize) (me : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (kid : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (k : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done k)
  | some o1 =>
    let j ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        others o1
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))) z
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v j
    let k1 ← sealed.tag a1 kid a j me
    let k2 ← seed_engine.k.K.plus k k1
    ok (cont (iter1, k2))

/-- [frazil::list::{frazil::list::List}::start_chain]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.start_chain_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (k : seed_engine.k.K) (me : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (kid : Array Std.U8 64#usize) (others : alloc.vec.Vec Std.Usize) :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, k1) => list.List.start_chain_loop.body a me z kid others iter1
      k1)
    (iter, k)

/-- [frazil::list::{frazil::list::List}::start_chain]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.start_chain
  (self : list.List) (signer : list.Signer) : Result list.List := do
  let b ← list.Signer.tags signer
  if b
  then
    let i ← 1#u32 <<< signer.share.me
    let i1 ← lift (~~~ i)
    let i2 ← lift (self.signers &&& i1)
    let others ← seed_engine.program.members i2
    let v := alloc.vec.Vec.with_capacity Std.U8 32#usize
    let key1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let i3 := alloc.vec.Vec.len others
    let k ←
      list.List.start_chain_loop { start := 0#usize, «end» := i3 } self.d
        self.own signer.share.me signer.layer signer.share.group.kid others
    let b1 ← list.Signer.holds signer rule.COIN_KEY
    let key2 ←
      if b1
      then
        do
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) key1
        let v2 ← seed_engine.k.K.encode k v1
        ok (deref_mut_back v2)
      else ok key1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) key2
    let s := alloc.vec.Vec.deref v1
    let a ← view.chain self.d signer.share.me s
    let k1 ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes k
    ok { self with chain := a, own := k1 }
  else
    let k ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes self.own
    ok { self with own := k }

/-- [frazil::list::{frazil::list::List}::add_tags]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.add_tags_loop.body
  (signer : list.Signer) (a : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (all : alloc.vec.Vec Std.Usize) (kid : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (terms : Slice seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    seed_engine.k.K)) (Slice seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        l
    if i != signer.share.me
    then
      let k ← Slice.index_usize terms l
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          z
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all l
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v i1
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          all l
      let k1 ← sealed.tag a1 kid a signer.share.me i2
      let k2 ← seed_engine.k.K.plus k k1
      let s ← Slice.update terms l k2
      ok (cont (iter1, s))
    else ok (cont (iter1, terms))

/-- [frazil::list::{frazil::list::List}::add_tags]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.add_tags_loop
  (signer : list.Signer) (iter : core.ops.range.Range Std.Usize)
  (a : Array Std.U8 64#usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (terms : Slice seed_engine.k.K) (all : alloc.vec.Vec Std.Usize)
  (kid : Array Std.U8 64#usize) :
  Result (Slice seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.List.add_tags_loop.body signer a z all kid
      iter1 terms1)
    (iter, terms)

/-- [frazil::list::{frazil::list::List}::add_tags]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.add_tags
  (self : list.List) (signer : list.Signer) (terms : Slice seed_engine.k.K) :
  Result (Slice seed_engine.k.K)
  := do
  let all ← seed_engine.program.members self.signers
  let b ← list.Signer.tags signer
  let i ← if b
          then ok (alloc.vec.Vec.len all)
          else ok 0#usize
  list.List.add_tags_loop signer { start := 0#usize, «end» := i } self.d
    signer.layer terms all signer.share.group.kid

/-- [frazil::list::{frazil::list::List}::keys]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.keys_loop.body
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

/-- [frazil::list::{frazil::list::List}::keys]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.keys_loop
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec seed_engine.k.K)
  (weight : seed_engine.k.K)
  (gap : zeroize.Zeroizing (Array seed_engine.k.K 2#usize))
  (terms : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, terms1) => list.List.keys_loop.body x weight gap iter1 terms1)
    (iter, terms)

/-- [frazil::list::{frazil::list::List}::keys]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.keys
  (self : list.List) (signer : list.Signer) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let weight ← list.Signer.weight signer self.signers 0#usize
  let k ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      self.points 0#usize
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      self.shown { «end» := 32#usize }
  let k1 ← seed_engine.k.K.decode s
  let k2 ← seed_engine.k.K.plus k k1
  let k3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice seed_engine.k.K)
      self.points 1#usize
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      self.shown { start := 32#usize }
  let k4 ← seed_engine.k.K.decode s1
  let k5 ← seed_engine.k.K.plus k3 k4
  let gap ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 2#usize [ k2, k5 ])
  let terms ←
    alloc.vec.from_elem seed_engine.k.K.Insts.CoreCloneClone
      seed_engine.k.K.ZERO signer.share.group.profile.t
  let i := alloc.vec.Vec.len terms
  let terms1 ←
    list.List.keys_loop { start := 0#usize, «end» := i } self.points weight gap
      terms
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut terms1)
  let s3 ← list.List.add_tags self signer s2
  let terms2 := deref_mut_back s3
  let (s4, _) ← lift (alloc.vec.Vec.deref_mut terms2)
  let (_, out1) ← list.List.put_k self signer (list.KEYS, 0#usize) s4 out
  ok out1

/-- [frazil::list::{frazil::list::List}::masks]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.masks_loop.body
  (n : view.Name) (v : alloc.vec.Vec (view.Name × view.Name)) (i : Std.U32)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec seed_engine.k.K) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec moulin_core.pick.Pick) (v4 : alloc.vec.Vec Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (b : Bool) (k : seed_engine.k.K)
  (b1 : Bool) (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (g : key.Group)
  (i2 : Std.Usize) (a4 : Array Std.U8 32#usize)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v9 : alloc.vec.Vec Std.U64)
  (a5 : Array Std.U8 64#usize) (k1 : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (weight : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (stock1 : stock.Stock)
  (terms : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × stock.Stock ×
    (alloc.vec.Vec Std.U64)) (stock.Stock × (alloc.vec.Vec Std.U64)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (stock1, terms))
  | some i3 =>
    let (_, n1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        view.Name)) v i3
    let stock2 ← stock.Stock.mark_kit stock1 n1 (some stock.Mark.Masked)
    let pads ←
      list.List.pads
        {
          coin := n,
          positions := v,
          signers := i,
          mu := a,
          first := a1,
          d := a2,
          steps := i1,
          chain := a3,
          points := v1,
          shown := v2,
          picks := v3,
          numbers := v4,
          accept := v5,
          unapproved := b,
          own := k,
          index := b1,
          rests := v6
        }
        {
          share :=
            {
              group := g,
              me := i2,
              own := a4,
              lanes := v7,
              ring := v8,
              gamma := v9,
              keys := a5
            },
          keys := k1,
          layer := z,
          table := ot,
          turns := z1,
          second := o,
          without := p,
          sealed := o1
        } (list.MASK, i3)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v4 i3
    let i5 ← seed_engine.large.mul weight i4
    let (s, _) ← lift (alloc.vec.Vec.deref_mut pads)
    let (i6, _) ← list.pad_p i5 s
    let i7 ← ct.open core.marker.CopyU64 i6
    let terms1 ← alloc.vec.Vec.push terms i7
    ok (cont (iter1, stock2, terms1))

/-- [frazil::list::{frazil::list::List}::masks]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.masks_loop
  (iter : core.ops.range.Range Std.Usize) (n : view.Name)
  (v : alloc.vec.Vec (view.Name × view.Name)) (i : Std.U32)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (i1 : Std.Usize) (a3 : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec seed_engine.k.K) (v2 : alloc.vec.Vec Std.U8)
  (v3 : alloc.vec.Vec moulin_core.pick.Pick) (v4 : alloc.vec.Vec Std.U64)
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (b : Bool) (k : seed_engine.k.K)
  (b1 : Bool) (v6 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (g : key.Group)
  (i2 : Std.Usize) (a4 : Array Std.U8 32#usize)
  (v7 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (v8 : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v9 : alloc.vec.Vec Std.U64)
  (a5 : Array Std.U8 64#usize) (k1 : seed_engine.keys.Keys)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (ot : moulin_core.pick.OffsetTable)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (o : Option (seed_engine.keys.Keys × fixed.Moved)) (p : (Std.U64 × Std.U64))
  (o1 : Option sealed.Own) (stock1 : stock.Stock) (weight : Std.U64)
  (terms : alloc.vec.Vec Std.U64) :
  Result (stock.Stock × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, stock2, terms1) => list.List.masks_loop.body n v i a a1 a2 i1
      a3 v1 v2 v3 v4 v5 b k b1 v6 g i2 a4 v7 v8 v9 a5 k1 z ot z1 o p o1 weight
      iter1 stock2 terms1)
    (iter, stock1, terms)

/-- [frazil::list::{frazil::list::List}::masks]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.masks
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  («from» : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (stock.Stock × (alloc.vec.Vec Std.U8))
  := do
  let weight ← seed_engine.large.lagrange self.signers signer.share.me
  let i := alloc.vec.Vec.len self.picks
  let i1 ← i - «from»
  let terms := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := alloc.vec.Vec.len self.picks
  let (stock2, terms1) ←
    list.List.masks_loop { start := «from», «end» := i2 } self.coin
      self.positions self.signers self.mu self.first self.d self.steps
      self.chain self.points self.shown self.picks self.numbers self.accept
      self.unapproved self.own self.index self.rests signer.share.group
      signer.share.me signer.share.own signer.share.lanes signer.share.ring
      signer.share.gamma signer.share.keys signer.keys signer.layer
      signer.table signer.turns signer.second signer.without signer.sealed
      stock1 weight terms
  let s := alloc.vec.Vec.deref terms1
  let out1 ← seed_engine.wire.put_wide out s 49#usize
  ok (stock2, out1)

/-- [frazil::list::{frazil::list::List}::pick_at]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.pick_at
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (i : Std.Usize) («to» : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List ×
    (alloc.vec.Vec Std.U8))
  := do
  let (n, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      view.Name)) self.positions i
  let o ← stock.Stock.attempt stock1 n
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, «to»)
  | some p =>
    let (ready, _) := p
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Std.U8)
        self.shown ()
    let s1 := alloc.vec.Vec.deref ready.w
    let o1 ←
      view.picked (signer.share.group, signer.table) (self.mu, s, self.first) i
        s1
    match o1 with
    | none => ok (core.result.Result.Err seed_engine.Abort.Test, self, «to»)
    | some picked =>
      let (_, n1) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
          view.Name)) self.positions i
      let o2 ← stock.Stock.kit stock1 n1
      match ready.kit with
      | none =>
        match o2 with
        | none =>
          ok (core.result.Result.Err seed_engine.Abort.Used, self, «to»)
        | some p1 =>
          let ((k, _), _) := p1
          let number ← list.Signer.number signer picked.pick ready k
          let v ← alloc.vec.Vec.push self.numbers number
          let to1 ← view.challenge picked.pick «to»
          let v1 ← alloc.vec.Vec.push self.picks picked.pick
          ok (core.result.Result.Ok (),
            { self with picks := v1, numbers := v }, to1)
      | some kit =>
        let number ← list.Signer.number signer picked.pick ready kit
        let v ← alloc.vec.Vec.push self.numbers number
        let to1 ← view.challenge picked.pick «to»
        let v1 ← alloc.vec.Vec.push self.picks picked.pick
        ok (core.result.Result.Ok (), { self with picks := v1, numbers := v },
          to1)

/-- [frazil::list::{frazil::list::List}::pick]: loop body 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop_body]
def _root_.frazil.list.List.pick_loop.body
  (signer : list.Signer) (stock1 : stock.Stock)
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
        list.List.pick_at self signer stock1 i challenges
      ok (cont (iter1, self1, challenges1, result1))
    else ok (cont (iter1, self, challenges, result))

/-- [frazil::list::{frazil::list::List}::pick]: loop 0:
    Source: 'frazil/src/list.rs' -/
@[rust_loop]
def _root_.frazil.list.List.pick_loop
  (iter : core.ops.range.Range Std.Usize) (self : list.List)
  (signer : list.Signer) (stock1 : stock.Stock)
  (challenges : alloc.vec.Vec Std.U8)
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (list.List × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    seed_engine.Abort))
  := do
  loop
    (fun (iter1, self1, challenges1, result1) => list.List.pick_loop.body
      signer stock1 iter1 self1 challenges1 result1)
    (iter, self, challenges, result)

/-- [frazil::list::{frazil::list::List}::pick]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.pick
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    list.List)
  := do
  let «from» := alloc.vec.Vec.len self.picks
  let i ← 52#usize * count
  let challenges := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← «from» + count
  let (self1, challenges1, result) ←
    list.List.pick_loop { start := «from», «end» := i1 } self signer stock1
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

/-- [frazil::list::{frazil::list::List}::step]:
    Source: 'frazil/src/list.rs' -/
def _root_.frazil.list.List.step
  (self : list.List) (signer : list.Signer) (stock1 : stock.Stock)
  (count : Std.Usize) (reply : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × list.List × stock.Stock
    × (alloc.vec.Vec Std.U8))
  := do
  let «from» := alloc.vec.Vec.len self.picks
  let sent := alloc.vec.Vec.len self.accept
  let r ← list.List.told self count reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let bodies ← list.List.due self signer.share.group.profile count
    let v ←
      if self.steps = 0#usize
      then alloc.slice.Slice.to_vec core.clone.CloneU8 reply
      else ok self.shown
    let (r1, self1) ←
      list.List.pick { self with shown := v } signer stock1 count
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1
      let a ← view.step self1.d count s reply
      let i ← self1.steps + 1#usize
      let i1 ← 69#usize * signer.share.group.profile.t
      let i2 ← view.body_bytes signer.share.group.profile
      let i3 ← bodies * i2
      let i4 ← i1 + i3
      let i5 ← 7#usize * count
      let i6 ← i4 + i5
      let i7 ← i6 + 64#usize
      let out1 ← alloc.vec.Vec.reserve Global out i7
      let (self2, out2) ←
        if sent = 0#usize
        then
          if bodies > 0#usize
          then
            do
            let out3 ←
              list.List.keys { self1 with d := a, steps := i } signer out1
            let self3 ←
              list.List.start_chain { self1 with d := a, steps := i } signer
            ok (self3, out3)
          else ok ({ self1 with d := a, steps := i }, out1)
        else ok ({ self1 with d := a, steps := i }, out1)
      let b ←
        core.cmp.PartialEq.ne.trait_default
          profile.Form.Insts.CoreCmpPartialEqForm
          signer.share.group.profile.form profile.Form.Three
      if b
      then
        let (r2, self3, out3) ← list.List.answer self2 signer stock1 out2
        ok (r2, self3, stock1, out3)
      else
        if bodies > 0#usize
        then
          let s1 := alloc.vec.Vec.deref val
          let (r2, self3, out3) ← list.List.release self2 signer stock1 s1 out2
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (stock2, out4) ←
              list.List.masks self3 signer stock1 «from» out3
            ok (core.result.Result.Ok (), self3, stock2, out4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame seed_engine.Abort) residual
            ok (r3, self3, stock1, out3)
        else
          let (stock2, out3) ← list.List.masks self2 signer stock1 «from» out2
          ok (core.result.Result.Ok (), self2, stock2, out3)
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

end frazil
