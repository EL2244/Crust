-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
import Rust.Graupel.Funs.Fips
import Rust.Graupel.Funs.Lib
import Rust.Graupel.Funs.Pads
import Rust.Graupel.Funs.Sharing
import Rust.Graupel.Funs.Wire
import Rust.Graupel.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::key::{graupel::key::GroupKey}::encode]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.GroupKey.encode
  (self : key.GroupKey) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.handle)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let out1 ← alloc.vec.Vec.push out self.threshold
  let out2 ← alloc.vec.Vec.push out1 self.parties
  let s1 ← lift (Array.to_slice self.public_key)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  let s2 ← lift (Array.to_slice self.table)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2

/-- [graupel::key::{graupel::key::GroupKey}::id]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.GroupKey.id
  (self : key.GroupKey) : Result (Array Std.U8 64#usize) := do
  let v ← key.GroupKey.encode self
  let s := alloc.vec.Vec.deref v
  hash.key_id s

/-- [graupel::key::{impl core::clone::Clone for graupel::key::GroupKey}::clone]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.GroupKey.Insts.CoreCloneClone.clone
  (self : key.GroupKey) : Result key.GroupKey := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.handle
  let i ← lift (core.clone.impls.CloneU8.clone self.threshold)
  let i1 ← lift (core.clone.impls.CloneU8.clone self.parties)
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.public_key
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.table
  ok
    { handle := a, threshold := i, parties := i1, public_key := a1, table := a2
    }

/-- Trait implementation: [graupel::key::{impl core::clone::Clone for graupel::key::GroupKey}]
    Source: 'graupel/core/src/key.rs' -/
@[reducible]
def _root_.graupel.key.GroupKey.Insts.CoreCloneClone : core.clone.Clone key.GroupKey := {
  clone := key.GroupKey.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [graupel::key::{impl core::marker::StructuralPartialEq for graupel::key::GroupKey}]
    Source: 'graupel/core/src/key.rs' -/
@[reducible]
def _root_.graupel.key.GroupKey.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq key.GroupKey := {
}

/-- [graupel::key::{impl core::cmp::PartialEq<graupel::key::GroupKey> for graupel::key::GroupKey}::eq]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.GroupKey.Insts.CoreCmpPartialEqGroupKey.eq
  (self : key.GroupKey) (other : key.GroupKey) : Result Bool := do
  if self.threshold = other.threshold
  then
    if self.parties = other.parties
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.handle
          other.handle
      if b
      then
        let b1 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            self.public_key other.public_key
        if b1
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 
            self.table other.table
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [graupel::key::{impl core::cmp::PartialEq<graupel::key::GroupKey> for graupel::key::GroupKey}]
    Source: 'graupel/core/src/key.rs' -/
@[reducible]
impl_def key.GroupKey.Insts.CoreCmpPartialEqGroupKey : core.cmp.PartialEq
  key.GroupKey key.GroupKey := {
  eq := key.GroupKey.Insts.CoreCmpPartialEqGroupKey.eq
  ne := core.cmp.PartialEq.ne.trait_default
    key.GroupKey.Insts.CoreCmpPartialEqGroupKey
}

/-- [graupel::key::{impl core::cmp::Eq for graupel::key::GroupKey}::assert_fields_are_eq]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.GroupKey.Insts.CoreCmpEq.assert_fields_are_eq
  (self : key.GroupKey) : Result Unit := do
  ok ()

/-- Trait implementation: [graupel::key::{impl core::cmp::Eq for graupel::key::GroupKey}]
    Source: 'graupel/core/src/key.rs' -/
@[reducible]
def _root_.graupel.key.GroupKey.Insts.CoreCmpEq : core.cmp.Eq key.GroupKey := {
  partialEqInst := key.GroupKey.Insts.CoreCmpPartialEqGroupKey
  assert_fields_are_eq := key.GroupKey.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [graupel::key::{graupel::key::GroupKey}::BYTES]
    Source: 'graupel/core/src/key.rs' -/
@[global_simps, irreducible]
def _root_.graupel.key.GroupKey.BYTES : Result Std.Usize := do
  let i ← 64#usize + 2#usize
  let i1 ← i + fips.PK_BYTES
  i1 + 64#usize

/-- [graupel::key::{graupel::key::GroupKey}::decode]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.GroupKey.decode
  (bytes : Slice Std.U8) : Result (core.result.Result key.GroupKey Abort) := do
  let i := Slice.len bytes
  let i1 ← key.GroupKey.BYTES
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let threshold ← Slice.index_usize bytes 64#usize
    let parties ← Slice.index_usize bytes 65#usize
    if threshold < 2#u8
    then ok (core.result.Result.Err Abort.Malformed)
    else
      if threshold > parties
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i2 ← lift (UScalar.cast .Usize parties)
        if i2 > MAX_PARTIES
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let a := Array.repeat 64#usize 0#u8
          let a1 := Array.repeat 1952#usize 0#u8
          let a2 := Array.repeat 64#usize 0#u8
          let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
              { «end» := 64#usize }
          let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
          let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut a1)
          let i3 ← 66#usize + fips.PK_BYTES
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
              { start := 66#usize, «end» := i3 }
          let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
          let (s6, to_slice_mut_back2) ← lift (Array.to_slice_mut a2)
          let i4 ← 66#usize + fips.PK_BYTES
          let s7 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
              { start := i4 }
          let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
          let a3 := to_slice_mut_back s2
          let a4 := to_slice_mut_back1 s5
          let a5 := to_slice_mut_back2 s8
          ok (core.result.Result.Ok
            { handle := a3, threshold, parties, public_key := a4, table := a5 })

/-- [graupel::key::report]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.report
  (order : Std.U64) (committee : Array Std.U8 64#usize) (group : key.GroupKey)
  (origin : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← 8#usize + 64#usize
  let i1 ← key.GroupKey.BYTES
  let i2 ← i + i1
  let i3 ← i2 + 64#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i3
  let a ← lift (core.num.U64.to_le_bytes order)
  let s ← lift (Array.to_slice a)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  let s1 ← lift (Array.to_slice committee)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
  let v ← key.GroupKey.encode group
  let s2 := alloc.vec.Vec.deref v
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s2
  let s3 ← lift (Array.to_slice origin)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s3

/-- [graupel::key::TAIL]
    Source: 'graupel/core/src/key.rs' -/
@[global_simps, irreducible]
def _root_.graupel.key.TAIL : Result Std.Usize := do
  let i ← 8#usize + 64#usize
  let i1 ← i + 64#usize
  i1 + 1#usize

/-- [graupel::key::REPORT_BYTES]
    Source: 'graupel/core/src/key.rs' -/
@[global_simps, irreducible]
def _root_.graupel.key.REPORT_BYTES : Result Std.Usize := do
  let i ← 8#usize + 64#usize
  let i1 ← key.GroupKey.BYTES
  let i2 ← i + i1
  i2 + 64#usize

/-- [graupel::key::held]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.held
  (N : Std.Usize) (secret : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 N))
  := do
  let a := Array.repeat N 0#u8
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize N
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (Array.Insts.ZeroizeZeroize N (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s secret
  let a2 := to_slice_mut_back s1
  ok (deref_mut_back a2)

/-- [graupel::key::zero]: loop body 0:
    Source: 'graupel/core/src/key.rs' -/
@[rust_loop_body]
def _root_.graupel.key.zero_loop.body
  (key1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (set : Std.U8)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done set)
  | some b =>
    let i ← Slice.index_usize key1 b
    let set1 ← lift (set ||| i)
    ok (cont (iter1, set1))

/-- [graupel::key::zero]: loop 0:
    Source: 'graupel/core/src/key.rs' -/
@[rust_loop]
def _root_.graupel.key.zero_loop
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice Std.U8) (set : Std.U8)
  :
  Result Std.U8
  := do
  loop
    (fun (iter1, set1) => key.zero_loop.body key1 iter1 set1)
    (iter, set)

/-- [graupel::key::zero]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.zero (key1 : Slice Std.U8) : Result Std.U16 := do
  let i := Slice.len key1
  let set ← key.zero_loop { start := 0#usize, «end» := i } key1 0#u8
  let i1 ← lift (UScalar.cast .U16 set)
  let i2 ← lift (core.num.U16.wrapping_sub i1 1#u16)
  i2 >>> 15#i32

/-- [graupel::key::{graupel::key::KeyShare}::coin_key]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.impl.coin_key
  (self : key.KeyShare) : Result (Array Std.U8 32#usize) := do
  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
    32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
    self.coin_key

/-- [graupel::key::{graupel::key::KeyShare}::pair_keys]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.impl.pair_keys
  (self : key.KeyShare) : Result (Slice Std.U8) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.pair_keys
  ok (alloc.vec.Vec.deref v)

/-- [graupel::key::{graupel::key::KeyShare}::party]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.impl.party (self : key.KeyShare) : Result Std.U8 := do
  ok self.party

/-- [graupel::key::{graupel::key::KeyShare}::group]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.impl.group (self : key.KeyShare) : Result key.GroupKey := do
  ok self.group

/-- [graupel::key::partly_erased]: loop body 0:
    Source: 'graupel/core/src/key.rs' -/
@[rust_loop_body]
def _root_.graupel.key.partly_erased_loop.body
  (gk : key.GroupKey) (i : Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z2 : zeroize.Zeroizing (Array Std.U8 32#usize)) (i1 : Std.U64)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (erased : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done erased)
  | some k =>
    let i2 ← k + 1#usize
    let i3 ←
      key.KeyShare.impl.party
        {
          group := gk,
          party := i,
          share := z,
          pair_keys := z1,
          coin_key := z2,
          order := i1,
          committee := a,
          origin := a1,
          mark := b
        }
    let i4 ← lift (UScalar.cast .Usize i3)
    if i2 != i4
    then
      let s ←
        key.KeyShare.impl.pair_keys
          {
            group := gk,
            party := i,
            share := z,
            pair_keys := z1,
            coin_key := z2,
            order := i1,
            committee := a,
            origin := a1,
            mark := b
          }
      let s1 ← wire.piece s pads.PAIR_KEY k
      let i5 ← key.zero s1
      let erased1 ← lift (erased ||| i5)
      ok (cont (iter1, erased1))
    else ok (cont (iter1, erased))

/-- [graupel::key::partly_erased]: loop 0:
    Source: 'graupel/core/src/key.rs' -/
@[rust_loop]
def _root_.graupel.key.partly_erased_loop
  (iter : core.ops.range.Range Std.Usize) (gk : key.GroupKey) (i : Std.U8)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z2 : zeroize.Zeroizing (Array Std.U8 32#usize)) (i1 : Std.U64)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize) (b : Bool)
  (erased : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, erased1) => key.partly_erased_loop.body gk i z z1 z2 i1 a a1 b
      iter1 erased1)
    (iter, erased)

/-- [graupel::key::partly_erased]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.partly_erased (share : key.KeyShare) : Result Bool := do
  let s ← lift (Array.to_slice share.committee)
  let i ← key.zero s
  let a ← key.KeyShare.impl.coin_key share
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let i1 ← key.zero s1
  let erased ← lift (i ||| i1)
  let gk ← key.KeyShare.impl.group share
  let i2 ← lift (UScalar.cast .Usize gk.parties)
  let erased1 ←
    key.partly_erased_loop { start := 0#usize, «end» := i2 } share.group
      share.party share.share share.pair_keys share.coin_key share.order
      share.committee share.origin share.mark erased
  let i3 ← core.hint.black_box erased1
  ct.open core.core.marker.CopyBool (i3 != 0#u16)

/-- [graupel::key::{graupel::key::KeyShare}::new]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.new
  (group : key.GroupKey) (party1 : Std.U8)
  (share : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (pair_keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (coin_key : zeroize.Zeroizing (Array Std.U8 32#usize)) (order : Std.U64)
  (committee : Array Std.U8 64#usize) (origin : Array Std.U8 64#usize) :
  Result key.KeyShare
  := do
  ok
    {
      group,
      party := party1,
      share,
      pair_keys,
      coin_key,
      order,
      committee,
      origin,
      mark := false
    }

/-- [graupel::key::{graupel::key::KeyShare}::set_mark]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.set_mark (self : key.KeyShare) : Result key.KeyShare := do
  ok { self with mark := true }

/-- [graupel::key::{graupel::key::KeyShare}::order]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.impl.order (self : key.KeyShare) : Result Std.U64 := do
  ok self.order

/-- [graupel::key::{graupel::key::KeyShare}::committee]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.impl.committee
  (self : key.KeyShare) : Result (Array Std.U8 64#usize) := do
  ok self.committee

/-- [graupel::key::{graupel::key::KeyShare}::share]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.impl.share
  (self : key.KeyShare) : Result (Slice Std.U32) := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.share
  ok (alloc.vec.Vec.deref v)

/-- [graupel::key::{graupel::key::KeyShare}::marked]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.marked (self : key.KeyShare) : Result Bool := do
  ok self.mark

/-- [graupel::key::{graupel::key::KeyShare}::report]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.report
  (self : key.KeyShare) : Result (alloc.vec.Vec Std.U8) := do
  key.report self.order self.committee self.group self.origin

/-- [graupel::key::{graupel::key::KeyShare}::encode]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.encode
  (self : key.KeyShare) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← key.GroupKey.BYTES
  let i1 ← i + 1#usize
  let i2 ← sharing.SHARE_BYTES
  let i3 ← i1 + i2
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.pair_keys
  let i4 := alloc.vec.Vec.len v
  let i5 ← i3 + i4
  let i6 ← i5 + 32#usize
  let i7 ← key.TAIL
  let i8 ← i6 + i7
  let v1 := alloc.vec.Vec.with_capacity Std.U8 i8
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
  let (v2, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v3 ← key.GroupKey.encode self.group
  let s := alloc.vec.Vec.deref v3
  let v4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
  let out1 := deref_mut_back v4
  let (v5, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v6 ← alloc.vec.Vec.push v5 self.party
  let out2 := deref_mut_back1 v6
  let (v7, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let v8 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.share
  let s1 := alloc.vec.Vec.deref v8
  let z ← sharing.write s1
  let v9 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v9
  let v10 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v7 s2
  let out3 := deref_mut_back2 v10
  let (v11, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out3
  let v12 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.pair_keys
  let s3 := alloc.vec.Vec.deref v12
  let v13 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v11 s3
  let out4 := deref_mut_back3 v13
  let (v14, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.coin_key
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let v15 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v14 s4
  let out5 := deref_mut_back4 v15
  let (v16, deref_mut_back5) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out5
  let a1 ← lift (core.num.U64.to_le_bytes self.order)
  let s5 ← lift (Array.to_slice a1)
  let v17 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v16 s5
  let out6 := deref_mut_back5 v17
  let (v18, deref_mut_back6) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out6
  let s6 ← lift (Array.to_slice self.committee)
  let v19 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v18 s6
  let out7 := deref_mut_back6 v19
  let (v20, deref_mut_back7) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out7
  let s7 ← lift (Array.to_slice self.origin)
  let v21 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v20 s7
  let out8 := deref_mut_back7 v21
  let (v22, deref_mut_back8) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out8
  let i9 ← lift (UScalar.cast_fromBool .U8 self.mark)
  let v23 ← alloc.vec.Vec.push v22 i9
  ok (deref_mut_back8 v23)

/-- [graupel::key::{graupel::key::KeyShare}::decode]:
    Source: 'graupel/core/src/key.rs' -/
def _root_.graupel.key.KeyShare.decode
  (bytes : Slice Std.U8) : Result (core.result.Result key.KeyShare Abort) := do
  let i ← key.GroupKey.BYTES
  let share_at ← i + 1#usize
  let i1 := Slice.len bytes
  if i1 < share_at
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 ← key.GroupKey.BYTES
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes
        { «end» := i2 }
    let r ← key.GroupKey.decode s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ← key.GroupKey.BYTES
      let party1 ← Slice.index_usize bytes i3
      let i4 ← sharing.SHARE_BYTES
      let keys_at ← share_at + i4
      if party1 < 1#u8
      then ok (core.result.Result.Err Abort.Malformed)
      else
        if party1 > val.parties
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i5 := Slice.len bytes
          let i6 ← lift (UScalar.cast .Usize val.parties)
          let i7 ← pads.PAIR_KEY * i6
          let i8 ← keys_at + i7
          let i9 ← i8 + 32#usize
          let i10 ← key.TAIL
          let i11 ← i9 + i10
          if i5 != i11
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let i12 := Slice.len bytes
            let i13 ← i12 - 1#usize
            let i14 ← Slice.index_usize bytes i13
            if i14 > 1#u8
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let s1 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                  { start := share_at, «end» := keys_at }
              let i15 ← graupel_fhe.opening.DEGREE
              let r1 ← sharing.read s1 i15
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                let i16 := Slice.len bytes
                let i17 ← key.TAIL
                let i18 ← i16 - i17
                let coin_at ← i18 - 32#usize
                let i19 := Slice.len bytes
                let i20 ← key.TAIL
                let tail ← i19 - i20
                let a := Array.repeat 32#usize 0#u8
                let z ←
                  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    a
                let (a1, deref_mut_back) ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                    (Array.Insts.ZeroizeZeroize 32#usize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    z
                let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
                let s3 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                    { start := coin_at, «end» := tail }
                let s4 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s2 s3
                let order := Array.repeat 8#usize 0#u8
                let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut order)
                let i21 ← tail + 8#usize
                let s6 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                    { start := tail, «end» := i21 }
                let s7 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
                let committee := Array.repeat 64#usize 0#u8
                let origin := Array.repeat 64#usize 0#u8
                let (s8, to_slice_mut_back2) ←
                  lift (Array.to_slice_mut committee)
                let i22 ← tail + 8#usize
                let i23 ← tail + 72#usize
                let s9 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                    { start := i22, «end» := i23 }
                let s10 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s8 s9
                let (s11, to_slice_mut_back3) ←
                  lift (Array.to_slice_mut origin)
                let i24 ← tail + 72#usize
                let i25 ← tail + 136#usize
                let s12 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                    { start := i24, «end» := i25 }
                let s13 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s11 s12
                let s14 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
                    { start := keys_at, «end» := coin_at }
                let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s14
                let z1 ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                    v
                let a2 := to_slice_mut_back s4
                let coin_key := deref_mut_back a2
                let order1 := to_slice_mut_back1 s7
                let i26 ← lift (core.num.U64.from_le_bytes order1)
                let committee1 := to_slice_mut_back2 s10
                let origin1 := to_slice_mut_back3 s13
                let i27 := Slice.len bytes
                let i28 ← i27 - 1#usize
                let i29 ← Slice.index_usize bytes i28
                let b ←
                  key.partly_erased
                    {
                      group := val,
                      party := party1,
                      share := val1,
                      pair_keys := z1,
                      coin_key,
                      order := i26,
                      committee := committee1,
                      origin := origin1,
                      mark := (i29 = 1#u8)
                    }
                if b
                then ok (core.result.Result.Err Abort.Malformed)
                else
                  ok (core.result.Result.Ok
                    {
                      group := val,
                      party := party1,
                      share := val1,
                      pair_keys := z1,
                      coin_key,
                      order := i26,
                      committee := committee1,
                      origin := origin1,
                      mark := (i29 = 1#u8)
                    })
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.KeyShare (core.convert.FromSame Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.KeyShare (core.convert.FromSame Abort) residual

end graupel
