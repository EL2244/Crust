-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
import Rust.OutsideTables.Ext
import Rust.OutsideTables.Funs.Draw
import Rust.OutsideTables.Funs.Pairs
import Rust.OutsideTables.Funs.Profile
import Rust.OutsideTables.Funs.Streams
import Rust.OutsideTables.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

variable [X : Ext]

/-- [outside_tables::key::{impl core::clone::Clone for outside_tables::key::Record}::clone]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.Insts.CoreCloneClone.clone
  (self : key.Record) : Result key.Record := do
  let p ← profile.Profile.Insts.CoreCloneClone.clone self.profile
  let g ← frazil.key.Group.Insts.CoreCloneClone.clone self.group
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.tie
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  ok { profile := p, group := g, tie := a, kid := a1, «name» := a2 }

/-- [outside_tables::key::xor]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.xor_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← Slice.index_usize a i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update a i i3
    ok (cont (iter1, s))

/-- [outside_tables::key::xor]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.xor_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U8) (b : Slice Std.U8)
  :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, a1) => key.xor_loop.body b iter1 a1)
    (iter, a)

/-- [outside_tables::key::xor]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.xor (a : Slice Std.U8) (b : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len a
  key.xor_loop { start := 0#usize, «end» := i } a b

/-- [outside_tables::key::sums]: loop body 1:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.sums_loop0_loop0.body
  (macs : Slice (alloc.vec.Vec Std.U8)) (a : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let v1 ← Slice.index_usize macs a
    let i1 ← 32#usize * i
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v1 { start := i1 }
    let s2 ← key.xor s s1
    let v2 := deref_mut_back s2
    let out1 := index_mut_back v2
    ok (cont (iter1, out1))

/-- [outside_tables::key::sums]: loop 1:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.sums_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (macs : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (a : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => key.sums_loop0_loop0.body macs a iter1 out1)
    (iter, out)

/-- [outside_tables::key::sums]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.sums_loop0.body
  (macs : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (core.result.Result (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)) seed_engine.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some a =>
    let v ← Slice.index_usize macs a
    let i := alloc.vec.Vec.len v
    let i1 ← 32#usize * count
    if i != i1
    then ok (done (core.result.Result.Err seed_engine.Abort.Malformed))
    else
      let out1 ←
        key.sums_loop0_loop0 { start := 0#usize, «end» := count } macs out a
      ok (cont (iter1, out1))

/-- [outside_tables::key::sums]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.sums_loop0
  (iter : core.ops.range.Range Std.Usize) (macs : Slice (alloc.vec.Vec Std.U8))
  (count : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  loop
    (fun (iter1, out1) => key.sums_loop0.body macs count iter1 out1)
    (iter, out)

/-- [outside_tables::key::sums]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.sums
  (macs : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize) (count : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 32#usize
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v
      count
  let i := Slice.len macs
  if i != m
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else key.sums_loop0 { start := 0#usize, «end» := m } macs count out

/-- [outside_tables::key::{impl core::ops::drop::Drop for outside_tables::key::Share}::drop]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.Insts.CoreOpsDropDrop.drop
  (self : key.Share) : Result key.Share := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.s1
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes)) self.ring
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self.gamma
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.bound
  ok { self with own := a, s1 := v, ring := v1, gamma := v2, bound := a1 }

/-- [outside_tables::key::HEAD]
    Source: 'outside-tables/src/key.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.key.HEAD : Result Std.Usize := do
  let i ← frazil.key.GROUP_BYTES
  i + 161#usize

/-- [outside_tables::key::{outside_tables::key::Share}::stored_bytes]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.stored_bytes (p : profile.Profile) : Result Std.Usize := do
  let s ← frazil.profile.Profile.small p.inner
  let i ← s.m * frazil.profile.BOTH
  let i1 ← frazil.profile.Profile.held p.inner
  let ring ← seed_engine.wire.bytes i i1
  let i2 ← seed_engine.wire.bytes 1280#usize 23#usize
  let i3 ← key.HEAD
  let i4 ← i3 + i2
  let i5 ← seed_engine.wire.bytes frazil.profile.GAMMA 49#usize
  let i6 ← i4 + i5
  let i7 ← profile.Profile.slots p
  let i8 ← ring + 57#usize
  let i9 ← i7 * i8
  i6 + i9

/-- [outside_tables::key::{outside_tables::key::Share}::vectors]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.Share.vectors_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v1 : alloc.vec.Vec forms.Both)
  (p : profile.Profile) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v s
    let s1 := alloc.vec.Vec.deref v3
    let i ← frazil.profile.Profile.held p.inner
    let v4 ← seed_engine.wire.put_wide v2 s1 i
    let out1 := deref_mut_back v4
    let (v5, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out1
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both) v1
        s
    let s2 := alloc.vec.Vec.deref b.p
    let v6 ← seed_engine.wire.put_wide v5 s2 49#usize
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice forms.Both) v1
        s
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) b1.k 0#usize
    let out2 := deref_mut_back1 v6
    let (v7, deref_mut_back2) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out2
    let v8 ← seed_engine.k.K.encode k v7
    let out3 := deref_mut_back2 v8
    ok (cont (iter1, out3))

/-- [outside_tables::key::{outside_tables::key::Share}::vectors]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.Share.vectors_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v1 : alloc.vec.Vec forms.Both)
  (p : profile.Profile) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => key.Share.vectors_loop.body v v1 p iter1 out1)
    (iter, out)

/-- [outside_tables::key::{outside_tables::key::Share}::vectors]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.vectors
  (self : key.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← key.Share.stored_bytes self.record.profile
  let i1 ← key.HEAD
  let i2 ← i - i1
  let i3 ← i2 + 16#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i3
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let s := alloc.vec.Vec.deref self.s1
  let v2 ← seed_engine.wire.put_values v1 s 23#usize
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let s1 := alloc.vec.Vec.deref self.gamma
  let v4 ← seed_engine.wire.put_wide v3 s1 49#usize
  let i4 ← profile.Profile.slots self.record.profile
  let out2 := deref_mut_back1 v4
  key.Share.vectors_loop { start := 0#usize, «end» := i4 } self.ring 
    self.locks self.record.profile out2

/-- [outside_tables::key::stores]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.stores
  (keys : seed_engine.keys.Keys) (pairs1 : pairs.Pairs) :
  Result (Array Std.U8 64#usize)
  := do
  let z ← pairs.Pairs.encode pairs1
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v
  let z1 ← seed_engine.keys.Keys.encode keys
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z1
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/stores") s2

/-- [outside_tables::key::{outside_tables::key::Share}::digest]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.digest
  (self : key.Share) (keys : seed_engine.keys.Keys) (pairs1 : pairs.Pairs) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← key.stores keys pairs1
  let stores ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let vectors ← key.Share.vectors self
  let s ← lift (Array.to_slice self.record.name)
  let a1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      stores
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors
  let s3 := alloc.vec.Vec.deref v
  let s4 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, s3 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/keys") s4

/-- [outside_tables::key::{outside_tables::key::Record}::fits]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.fits
  (self : key.Record) (pairs1 : pairs.Pairs) : Result Bool := do
  let b ←
    profile.Profile.Insts.CoreCmpPartialEqProfile.eq self.profile
      pairs1.profile
  if b
  then
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
      self.group.holders pairs1.helpers
  else ok false

/-- [outside_tables::key::{outside_tables::key::Share}::fits]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.fits
  (self : key.Share) (keys : seed_engine.keys.Keys) (pairs1 : pairs.Pairs) :
  Result Bool
  := do
  let b ← key.Record.fits self.record pairs1
  let (keys1, pairs2, names) ←
    if b
    then
      do
      let (p, b1) ←
        if keys.me = self.me
        then ok (pairs1, decide (pairs1.me = self.me))
        else ok (pairs1, false)
      ok (keys, p, b1)
    else ok (keys, pairs1, false)
  if names
  then
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.bound ()
    let a ← key.Share.digest self keys1 pairs2
    let s1 ← lift (Array.to_slice a)
    seed_engine.hash.same s s1
  else ok false

/-- [outside_tables::key::STACK]
    Source: 'outside-tables/src/key.rs' -/
@[global_simps, irreducible]
def _root_.outside_tables.key.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- Trait implementation: [outside_tables::key::{impl core::clone::Clone for outside_tables::key::Record}]
    Source: 'outside-tables/src/key.rs' -/
@[reducible]
def _root_.outside_tables.key.Record.Insts.CoreCloneClone : core.clone.Clone key.Record := {
  clone := key.Record.Insts.CoreCloneClone.clone
}

/-- [outside_tables::key::{outside_tables::key::Record}::group]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.impl.group (self : key.Record) : Result frazil.key.Group := do
  ok self.group

/-- [outside_tables::key::{outside_tables::key::Record}::kid]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.impl.kid
  (self : key.Record) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [outside_tables::key::{outside_tables::key::Record}::name]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.impl.name
  (self : key.Record) : Result (Array Std.U8 64#usize) := do
  ok self.name

/-- [outside_tables::key::{outside_tables::key::Record}::claim]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.claim
  (p : profile.Profile) (tie : Array Std.U8 64#usize) (group : Slice Std.U8) :
  Result (core.result.Result key.Record seed_engine.Abort)
  := do
  let a ← profile.Profile.encode p
  let s ← lift (Array.to_slice a)
  let s1 ← lift (Array.to_slice tie)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, group ]))
  let «name» ← seed_engine.hash.digest (Rust.toStr "frazil-outside/record") s2
  let r ← frazil.key.Group.decode group
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s3 ← lift (Array.to_slice val.kid)
    let s4 ← lift (Array.to_slice tie)
    let s5 ← lift (Array.to_slice (Array.make 2#usize [ s3, s4 ]))
    let kid ← seed_engine.hash.digest (Rust.toStr "frazil-outside/kid") s5
    let b ← profile.Profile.valid p
    if b
    then
      let b1 ←
        frazil.profile.Profile.Insts.CoreCmpPartialEqProfile.eq val.profile
          p.inner
      if b1
      then
        ok (core.result.Result.Ok
          { profile := p, group := val, tie, kid, «name» })
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Record (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::key::{outside_tables::key::Record}::admit]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.Record.admit_loop.body
  (i : Std.Usize) (a : Array Std.U8 64#usize)
  (layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (Array Std.U8 32#usize))) (zeroize.Zeroizing (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done want)
  | some a1 =>
    let (a2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) want
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        layer
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v a1
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a4 ← streams.mac a3 (Rust.toStr "frazil-outside/key") s1 a a1 i
    let s2 ← lift (Array.to_slice a4)
    let s3 ← key.xor s s2
    let a5 := index_mut_back s3
    let want1 := deref_mut_back a5
    ok (cont (iter1, want1))

/-- [outside_tables::key::{outside_tables::key::Record}::admit]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.Record.admit_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize)
  (layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (want : zeroize.Zeroizing (Array Std.U8 32#usize)) :
  Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, want1) => key.Record.admit_loop.body i a layer iter1 want1)
    (iter, want)

/-- [outside_tables::key::{outside_tables::key::Record}::admit]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.admit
  (pairs1 : pairs.Pairs) (message : Slice Std.U8) :
  Result (core.result.Result key.Record seed_engine.Abort)
  := do
  let i := Slice.len message
  let i1 ← frazil.key.GROUP_BYTES
  let i2 ← i1 + 32#usize
  if i != i2
  then ok (core.result.Result.Err seed_engine.Abort.Malformed)
  else
    let a ← pairs.Pairs.tie pairs1
    let i3 ← frazil.key.GROUP_BYTES
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message
        { «end» := i3 }
    let r ← key.Record.claim pairs1.profile a s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← key.Record.fits val pairs1
      if b
      then
        if pairs1.me < pairs1.profile.m
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let layer ← pairs.Pairs.layer pairs1 val.kid
          let a1 := Array.repeat 32#usize 0#u8
          let want ←
            zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
          let want1 ←
            key.Record.admit_loop
              { start := 0#usize, «end» := pairs1.profile.m } pairs1.me
              val.name layer want
          let a2 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) want1
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
          let i4 ← frazil.key.GROUP_BYTES
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
              { start := i4 }
          let b1 ← seed_engine.hash.same s1 s2
          if b1
          then ok (core.result.Result.Ok val)
          else ok (core.result.Result.Err seed_engine.Abort.Test)
      else ok (core.result.Result.Err seed_engine.Abort.Order)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Record (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::key::{outside_tables::key::Record}::tell]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.Record.tell_loop.body
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) sums i
    let s := alloc.vec.Vec.deref v1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let out1 := index_mut_back v2
    ok (cont (iter1, out1))

/-- [outside_tables::key::{outside_tables::key::Record}::tell]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.Record.tell_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => key.Record.tell_loop.body sums iter1 out1)
    (iter, out)

/-- [outside_tables::key::{outside_tables::key::Record}::tell]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Record.tell
  (self : key.Record) (macs : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let r ← key.sums macs self.profile.m self.profile.n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← frazil.key.Group.encode self.group
    let i := alloc.vec.Vec.len val
    let out ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v i
    let i1 := alloc.vec.Vec.len out
    let out1 ← key.Record.tell_loop { start := 0#usize, «end» := i1 } val out
    ok (core.result.Result.Ok out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- Trait implementation: [outside_tables::key::{impl core::ops::drop::Drop for outside_tables::key::Share}]
    Source: 'outside-tables/src/key.rs' -/
@[reducible]
def _root_.outside_tables.key.Share.Insts.CoreOpsDropDrop : core.ops.drop.Drop key.Share := {
  drop := key.Share.Insts.CoreOpsDropDrop.drop
}

/-- [outside_tables::key::stand_in]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.stand_in
  (p : profile.Profile) (terms : seed_engine.keys.Terms)
  (tie : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let a ← profile.Profile.encode p
  let s ← lift (Array.to_slice a)
  let v ← seed_engine.keys.Terms.encode terms
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice tie)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  seed_engine.hash.digest (Rust.toStr "frazil-outside/stand-in") s3

/-- [outside_tables::key::read]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.read_loop.body
  (bound : Std.U64) (out : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «over»)
  | some i =>
    let i1 ← bound - 1#u64
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) out i
    let i3 ← lift (core.num.U64.wrapping_sub i1 i2)
    let i4 ← i3 >>> 63#i32
    let over1 ← lift («over» ||| i4)
    ok (cont (iter1, over1))

/-- [outside_tables::key::read]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.read_loop
  (iter : core.ops.range.Range Std.Usize) (bound : Std.U64) («over» : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, over1) => key.read_loop.body bound out iter1 over1)
    (iter, «over»)

/-- [outside_tables::key::read]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.read
  (b : Slice Std.U8) («at» : Std.Usize) (count : Std.Usize) (bits : Std.Usize)
  (bound : Std.U64) («over» : Std.U64) :
  Result ((alloc.vec.Vec Std.U64) × Std.Usize × Std.U64)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
  let len ← seed_engine.wire.bytes count bits
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let i ← «at» + len
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) b { start := «at», «end» := i }
  let s2 ← seed_engine.wire.add_wide s s1 bits true
  let out1 := deref_mut_back s2
  let over1 ←
    key.read_loop { start := 0#usize, «end» := count } bound «over» out1
  let i1 ← «at» + len
  let i2 ← i1 - 1#usize
  let i3 ← Slice.index_usize b i2
  let i4 ← lift (UScalar.cast .U64 i3)
  let i5 ← count * bits
  let i6 ← 8#usize + i5
  let i7 ← 8#usize * len
  let i8 ← i6 - i7
  let i9 ← i4 >>> i8
  let over2 ← lift (over1 ||| i9)
  let at1 ← «at» + len
  ok (out1, at1, over2)

/-- [outside_tables::key::{outside_tables::key::Share}::of]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.of
  («from» : frazil.key.Share) (keys : seed_engine.keys.Keys)
  (pairs1 : pairs.Pairs) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let a ← pairs.Pairs.tie pairs1
  let g ← frazil.key.Share.impl.group «from»
  let v ← frazil.key.Group.encode g
  let s := alloc.vec.Vec.deref v
  let r ← key.Record.claim pairs1.profile a s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (lanes, ring, gamma) ← frazil.key.Share.points «from»
    let locks ← draw.locks keys val.kid
    let v1 ← Slice.index_usize lanes 0#usize
    let s1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 v1
    let ring1 ←
      alloc.slice.Slice.to_vec (core.clone.CloneallocvecVec
        core.clone.CloneU64) ring
    let gamma1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 gamma
    let a1 := Array.repeat 32#usize 0#u8
    let a2 := Array.repeat 64#usize 0#u8
    let vectors ←
      key.Share.vectors
        {
          record := val,
          me := keys.me,
          own := a1,
          s1,
          ring := ring1,
          gamma := gamma1,
          locks,
          bound := a2
        }
    let s2 ← lift (Array.to_slice fresh)
    let s3 ← lift (Array.to_slice val.kid)
    let i ← lift (UScalar.cast .U8 keys.me)
    let s4 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) vectors
    let s5 := alloc.vec.Vec.deref v2
    let s6 ← lift (Array.to_slice (Array.make 4#usize [ s2, s3, s4, s5 ]))
    let s7 ← seed_engine.hash.oracle (Rust.toStr "frazil-outside/own") s6
    let (s8, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let (_, s9) ← mldsa.keccak.Stream.squeeze s7 s8
    let own := index_mut_back s9
    let a3 ←
      key.Share.digest
        {
          record := val,
          me := keys.me,
          own,
          s1,
          ring := ring1,
          gamma := gamma1,
          locks,
          bound := a2
        } keys pairs1
    ok (core.result.Result.Ok
      {
        record := val,
        me := keys.me,
        own,
        s1,
        ring := ring1,
        gamma := gamma1,
        locks,
        bound := a3
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      key.Share (core.convert.FromSame seed_engine.Abort) residual

/-- [outside_tables::key::{outside_tables::key::Share}::record]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.impl.record (self : key.Share) : Result key.Record := do
  ok self.record

/-- [outside_tables::key::{outside_tables::key::Share}::macs]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.Share.macs_loop.body
  («name» : Array Std.U8 64#usize) (i : Std.Usize)
  (layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        layer
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v j
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let a1 ← streams.mac a (Rust.toStr "frazil-outside/key") s «name» i j
    let s1 ← lift (Array.to_slice a1)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [outside_tables::key::{outside_tables::key::Share}::macs]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.Share.macs_loop
  (iter : core.ops.range.Range Std.Usize) («name» : Array Std.U8 64#usize)
  (i : Std.Usize)
  (layer : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => key.Share.macs_loop.body «name» i layer iter1 out1)
    (iter, out)

/-- [outside_tables::key::{outside_tables::key::Share}::macs]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.macs
  (self : key.Share) (keys : seed_engine.keys.Keys) (pairs1 : pairs.Pairs) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let b ← key.Share.fits self keys pairs1
  if b
  then
    let layer ← pairs.Pairs.layer pairs1 self.record.kid
    let i ← 32#usize * self.record.profile.n
    let out := alloc.vec.Vec.with_capacity Std.U8 i
    let i1 ← profile.Profile.parties self.record.profile
    let out1 ←
      key.Share.macs_loop { start := self.record.profile.m, «end» := i1 }
        self.record.name self.me layer out
    let s := alloc.vec.Vec.deref out1
    ct.open_slice core.marker.CopyU8 s
    ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::key::{outside_tables::key::Share}::encode]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.encode
  (self : key.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← key.Share.stored_bytes self.record.profile
  let i1 ← i + 16#usize
  let v := alloc.vec.Vec.with_capacity Std.U8 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← frazil.key.Group.encode self.record.group
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let i2 ← lift (UScalar.cast .U8 self.me)
  let v5 ← alloc.vec.Vec.push v4 i2
  let out2 := deref_mut_back1 v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let s1 ← lift (Array.to_slice self.record.tie)
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s1
  let out3 := deref_mut_back2 v7
  let (v8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.own ()
  let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s2
  let out4 := deref_mut_back3 v9
  let (v10, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) self.bound ()
  let v11 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v10 s3
  let out5 := deref_mut_back4 v11
  let (v12, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out5
  let z ← key.Share.vectors self
  let v13 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v13
  let v14 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v12 s4
  ok (deref_mut_back5 v14)

/-- [outside_tables::key::{outside_tables::key::Share}::decode]: loop body 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.Share.decode_loop0.body
  (s1 : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (s11 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s11)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) s1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        s11 i
    let i2 ← lift (UScalar.cast .U32 i1)
    let s12 := index_mut_back i2
    ok (cont (iter1, s12))

/-- [outside_tables::key::{outside_tables::key::Share}::decode]: loop 0:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.Share.decode_loop0
  (iter : core.ops.range.Range Std.Usize) (s1 : alloc.vec.Vec Std.U32)
  (s11 : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, s12) => key.Share.decode_loop0.body s11 iter1 s12)
    (iter, s1)

/-- [outside_tables::key::{outside_tables::key::Share}::decode]: loop body 1:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop_body]
def _root_.outside_tables.key.Share.decode_loop1.body
  (p : profile.Profile) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (v1 : alloc.vec.Vec forms.Both)
  («at» : Std.Usize) («over» : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64)) × (alloc.vec.Vec forms.Both) × Std.Usize ×
    Std.U64) (profile.Profile × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec forms.Both) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, v, v1, «over»))
  | some _ =>
    let s ← frazil.profile.Profile.small p.inner
    let count ← s.m * frazil.profile.BOTH
    let bits ← frazil.profile.Profile.held p.inner
    let i ← 1#u64 <<< bits
    let (v2, at1, over1) ← key.read b «at» count bits i «over»
    let v3 ← alloc.vec.Vec.push v v2
    let i1 ← seed_engine.large.P
    let (lock, at2, over2) ← key.read b at1 4#usize 49#usize i1 over1
    let i2 ← at2 + 32#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := at2, «end» := i2 }
    let k ← seed_engine.k.K.decode s1
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ k ] : Array
        seed_engine.k.K 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let v4 ← alloc.vec.Vec.push v1 ({ p := lock, k := ret } : forms.Both)
    let at3 ← at2 + 32#usize
    ok (cont (iter1, v3, v4, at3, over2))

/-- [outside_tables::key::{outside_tables::key::Share}::decode]: loop 1:
    Source: 'outside-tables/src/key.rs' -/
@[rust_loop]
def _root_.outside_tables.key.Share.decode_loop1
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (b : Slice Std.U8) (v : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (v1 : alloc.vec.Vec forms.Both) («at» : Std.Usize) («over» : Std.U64) :
  Result (profile.Profile × (alloc.vec.Vec (alloc.vec.Vec Std.U64)) ×
    (alloc.vec.Vec forms.Both) × Std.U64)
  := do
  loop
    (fun (iter1, v2, v3, at1, over1) => key.Share.decode_loop1.body p b iter1
      v2 v3 at1 over1)
    (iter, v, v1, «at», «over»)

/-- [outside_tables::key::{outside_tables::key::Share}::decode]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Share.decode
  (p : profile.Profile) (b : Slice Std.U8) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let b1 ← profile.Profile.valid p
  if b1
  then
    let i := Slice.len b
    let i1 ← key.Share.stored_bytes p
    if i != i1
    then ok (core.result.Result.Err seed_engine.Abort.Malformed)
    else
      let i2 ← frazil.key.GROUP_BYTES
      let i3 ← Slice.index_usize b i2
      let i4 ← ct.open core.marker.CopyU8 i3
      let me ← lift (UScalar.cast .Usize i4)
      let tie := Array.repeat 64#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut tie)
      let i5 ← frazil.key.GROUP_BYTES
      let i6 ← i5 + 1#usize
      let i7 ← frazil.key.GROUP_BYTES
      let i8 ← i7 + 65#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := i6, «end» := i8 }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let tie1 := to_slice_mut_back s2
      let a ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) tie1
      let i9 ← frazil.key.GROUP_BYTES
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
          { «end» := i9 }
      let r ← key.Record.claim p a s3
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a1 := Array.repeat 32#usize 0#u8
        let a2 := Array.repeat 64#usize 0#u8
        let s11 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 1280#usize
        let i10 ← profile.Profile.slots p
        let ring := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U64) i10
        let i11 ← profile.Profile.slots p
        let locks := alloc.vec.Vec.with_capacity forms.Both i11
        let «at» ← key.HEAD
        let (s4, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
        let i12 ← «at» - 96#usize
        let i13 ← «at» - 64#usize
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := i12, «end» := i13 }
        let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
        let (s7, to_slice_mut_back2) ← lift (Array.to_slice_mut a2)
        let i14 ← «at» - 64#usize
        let s8 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := i14, «end» := «at» }
        let s9 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
        let i15 ← lift (UScalar.cast .U64 mldsa.ring.Q)
        let (v, at1, «over») ← key.read b «at» 1280#usize 23#usize i15 0#u64
        let s12 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
        let bound := to_slice_mut_back2 s9
        let own := to_slice_mut_back1 s6
        let v1 ←
          key.Share.decode_loop0 { start := 0#usize, «end» := 1280#usize } s11
            s12
        let i16 ← seed_engine.large.P
        let (v2, at2, over1) ←
          key.read b at1 frazil.profile.GAMMA 49#usize i16 «over»
        let i17 ← profile.Profile.slots p
        let (p1, v3, v4, over2) ←
          key.Share.decode_loop1 { start := 0#usize, «end» := i17 } p b ring
            locks at2 over1
        let b2 ← ct.open core.core.marker.CopyBool (over2 = 0#u64)
        if b2
        then
          if me < p1.m
          then
            ok (core.result.Result.Ok
              {
                record := val,
                me,
                own,
                s1 := v1,
                ring := v3,
                gamma := v2,
                locks := v4,
                bound
              })
          else ok (core.result.Result.Err seed_engine.Abort.Malformed)
        else ok (core.result.Result.Err seed_engine.Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Share (core.convert.FromSame seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::key::{outside_tables::key::Keygen}::new]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Keygen.new
  (keys : seed_engine.keys.Keys) (pairs1 : pairs.Pairs)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (key.Keygen × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      keys.terms.holders pairs1.helpers
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    if keys.me != pairs1.me
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      let a ← pairs.Pairs.tie pairs1
      let kid ← key.stand_in pairs1.profile keys.terms a
      let r ← frazil.keygen.Keygen.named pairs1.profile.inner keys kid fresh
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (inner, salt) := val
        let a1 ← key.stores keys pairs1
        let z ←
          zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
        ok (core.result.Result.Ok ({ inner, stored := z }, salt))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (key.Keygen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual

/-- [outside_tables::key::{outside_tables::key::Keygen}::step]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Keygen.step
  (self : key.Keygen) (keys : seed_engine.keys.Keys) (message : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    key.Keygen)
  := do
  let (r, k) ← frazil.keygen.Keygen.step self.inner keys message
  ok (r, { self with inner := k })

/-- [outside_tables::key::{outside_tables::key::Keygen}::waits_for_verdict]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Keygen.waits_for_verdict (self : key.Keygen) : Result Bool := do
  frazil.keygen.Keygen.waits_for_verdict self.inner

/-- [outside_tables::key::{outside_tables::key::Keygen}::finish]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Keygen.finish
  (self : key.Keygen) (keys : seed_engine.keys.Keys) (pairs1 : pairs.Pairs)
  (reply : Slice Std.U8) (fresh : Array Std.U8 32#usize) :
  Result (core.result.Result key.Share seed_engine.Abort)
  := do
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.stored
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let a1 ← key.stores keys pairs1
  let s1 ← lift (Array.to_slice a1)
  let b ← seed_engine.hash.same s s1
  if b
  then
    let r ← frazil.keygen.Keygen.finish self.inner keys reply fresh
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      key.Share.of val keys pairs1 fresh
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Share (core.convert.FromSame seed_engine.Abort) residual
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::key::{outside_tables::key::Host}::new]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Host.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms)
  (setup : Array Std.U8 64#usize) (tie : Array Std.U8 64#usize) :
  Result (core.result.Result key.Host seed_engine.Abort)
  := do
  let b ← profile.Profile.valid p
  if b
  then
    let b1 ← profile.Profile.fits p terms
    if b1
    then
      let r ← frazil.keygen.Host.new p.inner terms setup
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← key.stand_in p terms tie
        ok (core.result.Result.Ok
          { inner := val, profile := p, tie, kid := (some a) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Host (core.convert.FromSame seed_engine.Abort) residual
    else ok (core.result.Result.Err seed_engine.Abort.Order)
  else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [outside_tables::key::{outside_tables::key::Host}::round]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Host.round
  (self : key.Host) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × key.Host)
  := do
  let (o, o1) := core.option.Option.take self.kid
  match o with
  | none =>
    let (r, h) ← frazil.keygen.Host.round self.inner messages
    ok (r, { self with inner := h, kid := o1 })
  | some kid =>
    let (r, h) ← frazil.keygen.Host.named self.inner kid messages
    ok (r, { self with inner := h, kid := o1 })

/-- [outside_tables::key::{outside_tables::key::Host}::record]:
    Source: 'outside-tables/src/key.rs' -/
def _root_.outside_tables.key.Host.record
  (self : key.Host) :
  Result (core.result.Result key.Record seed_engine.Abort)
  := do
  let o ← frazil.keygen.Host.group self.inner
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Test)
  | some group =>
    let v ← frazil.key.Group.encode group
    let s := alloc.vec.Vec.deref v
    key.Record.claim self.profile self.tie s

end outside_tables
