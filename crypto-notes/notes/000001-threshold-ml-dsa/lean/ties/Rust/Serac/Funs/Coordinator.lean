-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.Answer
import Rust.Serac.Funs.Attempts
import Rust.Serac.Funs.CoreSrcArrayEquality
import Rust.Serac.Funs.CoreSrcOption
import Rust.Serac.Funs.Deposits
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.Kits
import Rust.Serac.Funs.Nonces
import Rust.Serac.Funs.Order
import Rust.Serac.Funs.Party
import Rust.Serac.Funs.Pool
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Release
import Rust.Serac.Funs.Rule
import Rust.Serac.Funs.Sealed
import Rust.Serac.Funs.Sign
import Rust.Serac.Funs.View
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.SwapRemove
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecClear
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::coordinator::{impl core::clone::Clone for serac::coordinator::Counts}::clone]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [serac::coordinator::{impl core::clone::Clone for serac::coordinator::Counts}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::coordinator::{impl core::marker::Copy for serac::coordinator::Counts}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [serac::coordinator::{impl core::default::Default for serac::coordinator::Counts}::default]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  let p ←
    Pair.Insts.CoreDefaultDefault.default core.default.DefaultU64
      core.default.DefaultU64
  ok
    {
      started := (core.default.DefaultU64.default),
      tried := (core.default.DefaultU64.default),
      stages := (core.default.DefaultU64.default),
      kits := (core.default.DefaultU64.default),
      nonces := (core.default.DefaultU64.default),
      passed := (core.default.DefaultU64.default),
      void := (core.default.DefaultU64.default),
      lost := p
    }

/-- Trait implementation: [serac::coordinator::{impl core::default::Default for serac::coordinator::Counts}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [serac::coordinator::{impl core::marker::StructuralPartialEq for serac::coordinator::Counts}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [serac::coordinator::{impl core::cmp::PartialEq<serac::coordinator::Counts> for serac::coordinator::Counts}::eq]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.started = other.started
  then
    if self.tried = other.tried
    then
      if self.stages = other.stages
      then
        if self.kits = other.kits
        then
          if self.nonces = other.nonces
          then
            if self.passed = other.passed
            then
              if self.void = other.void
              then
                Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqU64
                  core.cmp.PartialEqU64 self.lost other.lost
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [serac::coordinator::{impl core::cmp::PartialEq<serac::coordinator::Counts> for serac::coordinator::Counts}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [serac::coordinator::{impl core::cmp::Eq for serac::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::coordinator::{impl core::cmp::Eq for serac::coordinator::Counts}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [serac::coordinator::{impl core::clone::Clone for serac::coordinator::Want}::clone]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Want.Insts.CoreCloneClone.clone
  (self : coordinator.Want) : Result coordinator.Want := do
  ok self

/-- Trait implementation: [serac::coordinator::{impl core::clone::Clone for serac::coordinator::Want}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Want.Insts.CoreCloneClone : core.clone.Clone coordinator.Want
  := {
  clone := coordinator.Want.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [serac::coordinator::{impl core::marker::Copy for serac::coordinator::Want}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Want.Insts.CoreMarkerCopy : core.marker.Copy coordinator.Want
  := {
  cloneInst := coordinator.Want.Insts.CoreCloneClone
}

/-- Trait implementation: [serac::coordinator::{impl core::marker::StructuralPartialEq for serac::coordinator::Want}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Want.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Want := {
}

/-- [serac::coordinator::{impl core::cmp::PartialEq<serac::coordinator::Want> for serac::coordinator::Want}::eq]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Want.Insts.CoreCmpPartialEqWant.eq
  (self : coordinator.Want) (other : coordinator.Want) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [serac::coordinator::{impl core::cmp::PartialEq<serac::coordinator::Want> for serac::coordinator::Want}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Want.Insts.CoreCmpPartialEqWant : core.cmp.PartialEq
  coordinator.Want coordinator.Want := {
  eq := coordinator.Want.Insts.CoreCmpPartialEqWant.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Want.Insts.CoreCmpPartialEqWant
}

/-- [serac::coordinator::{impl core::cmp::Eq for serac::coordinator::Want}::assert_fields_are_eq]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Want.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Want) : Result Unit := do
  ok ()

/-- Trait implementation: [serac::coordinator::{impl core::cmp::Eq for serac::coordinator::Want}]
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.Want.Insts.CoreCmpEq : core.cmp.Eq coordinator.Want := {
  partialEqInst := coordinator.Want.Insts.CoreCmpPartialEqWant
  assert_fields_are_eq := coordinator.Want.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [serac::coordinator::PILE]
    Source: 'serac/src/coordinator.rs' -/
@[global_simps, irreducible] def _root_.serac.coordinator.PILE : Std.Usize := 8#usize

/-- [serac::coordinator::head]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.head
  (out : alloc.vec.Vec Std.U8) (kind : Std.U8) (batch : Array Std.U8 64#usize)
  (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← alloc.vec.Vec.push out kind
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) batch
      { «end» := 8#usize }
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let i ← lift (UScalar.cast .U8 k)
  alloc.vec.Vec.push out2 i

/-- [serac::coordinator::heads]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.heads_loop.body
  (kind : Std.U8) (batch : Array Std.U8 64#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize out i
    let v1 ← coordinator.head v kind batch k
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [serac::coordinator::heads]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.heads_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (kind : Std.U8) (batch : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.heads_loop.body kind batch k iter1 out1)
    (iter, out)

/-- [serac::coordinator::heads]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.heads
  (out : Slice (alloc.vec.Vec Std.U8)) (kind : Std.U8)
  (batch : Array Std.U8 64#usize) (k : Std.Usize) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len out
  coordinator.heads_loop { start := 0#usize, «end» := i } out kind batch k

/-- [serac::coordinator::listed]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.listed_loop.body
  (names : Slice order.Name) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let n ← Slice.index_usize names i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) n.batch
        { «end» := 8#usize }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let n1 ← Slice.index_usize names i
    let i1 ← lift (UScalar.cast .U16 n1.index)
    let a ← lift (core.num.U16.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s1
    ok (cont (iter1, out2))

/-- [serac::coordinator::listed]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.listed_loop
  (iter : core.ops.range.Range Std.Usize) (names : Slice order.Name)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.listed_loop.body names iter1 out1)
    (iter, out)

/-- [serac::coordinator::listed]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.listed
  (names : Slice order.Name) (most : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len names
  let i1 ← if i < most
           then ok (Slice.len names)
           else ok most
  coordinator.listed_loop { start := 0#usize, «end» := i1 } names
    (alloc.vec.Vec.new Std.U8)

/-- [serac::coordinator::made_in]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.made_in_loop.body
  (items1 : Slice coordinator.Known) (batch : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize items1 i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 k.name.batch
        batch
    ok (cont (iter1, out || b))

/-- [serac::coordinator::made_in]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.made_in_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batch : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.made_in_loop.body items1 batch iter1
      out1)
    (iter, out)

/-- [serac::coordinator::made_in]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.made_in
  (items1 : Slice coordinator.Known) (batch : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len items1
  coordinator.made_in_loop { start := 0#usize, «end» := i } items1 batch false

/-- [serac::coordinator::ready_in]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.ready_in_loop.body
  (ready : Slice coordinator.Ready) (batch : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let r ← Slice.index_usize ready i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.batch batch
    ok (cont (iter1, out || b))

/-- [serac::coordinator::ready_in]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.ready_in_loop
  (iter : core.ops.range.Range Std.Usize) (ready : Slice coordinator.Ready)
  (batch : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.ready_in_loop.body ready batch iter1
      out1)
    (iter, out)

/-- [serac::coordinator::ready_in]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.ready_in
  (ready : Slice coordinator.Ready) (batch : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len ready
  coordinator.ready_in_loop { start := 0#usize, «end» := i } ready batch false

/-- [serac::coordinator::flies_in]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.flies_in
  (live : Option coordinator.Live) (batch : Array Std.U8 64#usize) :
  Result Bool
  := do
  match live with
  | none => ok false
  | some live1 =>
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 live1.of.batch
      batch

/-- [serac::coordinator::sized]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.sized_loop.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let v ← Slice.index_usize messages i
    let i1 := alloc.vec.Vec.len v
    ok (cont (iter1, good && (i1 = len)))

/-- [serac::coordinator::sized]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.sized_loop.body messages len iter1
      good1)
    (iter, good)

/-- [serac::coordinator::sized]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.sized
  (messages : Slice (alloc.vec.Vec Std.U8)) (count : Std.Usize)
  (len : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len messages
  let i1 := Slice.len messages
  coordinator.sized_loop { start := 0#usize, «end» := i1 } messages len (i =
    count)

/-- [serac::coordinator::counts]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.counts
  (want : coordinator.Want) (count : Std.Usize) : Result Bool := do
  if count > 0#usize
  then
    let b ←
      core.cmp.PartialEq.ne.trait_default
        coordinator.Want.Insts.CoreCmpPartialEqWant want
        coordinator.Want.Attempts
    if b
    then ok true
    else ok (count <= profile.MOST_ATTEMPTS)
  else ok false

/-- [serac::coordinator::digests]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.digests_loop.body
  (salts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let v ← Slice.index_usize salts i
    let s1 := alloc.vec.Vec.deref v
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let out1 := index_mut_back a1
    ok (cont (iter1, out1))

/-- [serac::coordinator::digests]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.digests_loop
  (iter : core.ops.range.Range Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => coordinator.digests_loop.body salts iter1 out1)
    (iter, out)

/-- [serac::coordinator::digests]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.digests
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let i := Slice.len salts
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a i
  let i1 := Slice.len salts
  coordinator.digests_loop { start := 0#usize, «end» := i1 } salts out

/-- [serac::coordinator::lists]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.lists_loop.body
  (batches : Slice (Array Std.U8 64#usize)) (batch : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let a ← Slice.index_usize batches b
    let b1 ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a batch
    ok (cont (iter1, out || b1))

/-- [serac::coordinator::lists]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.lists_loop
  (iter : core.ops.range.Range Std.Usize)
  (batches : Slice (Array Std.U8 64#usize)) (batch : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.lists_loop.body batches batch iter1 out1)
    (iter, out)

/-- [serac::coordinator::lists]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.lists
  (batches : Slice (Array Std.U8 64#usize)) (batch : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len batches
  coordinator.lists_loop { start := 0#usize, «end» := i } batches batch false

/-- [serac::coordinator::find]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.find_loop.body
  (items1 : Slice coordinator.Known) («name» : order.Name)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize items1 i
    let b ← order.Name.Insts.CoreCmpPartialEqName.eq k.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [serac::coordinator::find]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.find_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  («name» : order.Name) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.find_loop.body items1 «name» iter1 out1)
    (iter, out)

/-- [serac::coordinator::find]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.find
  (items1 : Slice coordinator.Known) («name» : order.Name) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len items1
  coordinator.find_loop { start := 0#usize, «end» := i } items1 «name» none

/-- [serac::coordinator::set]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.set_loop.body
  («from» : pool.State) («to» : pool.State)
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    coordinator.Known)) (Slice coordinator.Known))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done items1)
  | some i =>
    let k ← Slice.index_usize items1 i
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq k.state «from»
    if b
    then
      let (k1, index_mut_back) ← Slice.index_mut_usize items1 i
      let s := index_mut_back { k1 with state := «to» }
      ok (cont (iter1, s))
    else ok (cont (iter1, items1))

/-- [serac::coordinator::set]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.set_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  («from» : pool.State) («to» : pool.State) :
  Result (Slice coordinator.Known)
  := do
  loop
    (fun (iter1, items2) => coordinator.set_loop.body «from» «to» iter1 items2)
    (iter, items1)

/-- [serac::coordinator::set]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.set
  (items1 : Slice coordinator.Known) («from» : pool.State) («to» : pool.State)
  :
  Result (Slice coordinator.Known)
  := do
  let i := Slice.len items1
  coordinator.set_loop { start := 0#usize, «end» := i } items1 «from» «to»

/-- [serac::coordinator::stocked]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.stocked_loop.body
  (pools : Slice coordinator.Kits) («name» : Option (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize pools i
    let b ← alloc.vec.Vec.is_empty Global k.free
    if b
    then ok (cont (iter1, out))
    else
      let b1 := core.option.Option.is_none «name»
      if b1
      then ok (cont (iter1, o))
      else
        let k1 ← Slice.index_usize pools i
        let b2 ←
          core.option.Option.Insts.CoreCmpPartialEqOption.eq
            (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
            «name» (some k1.name)
        if b2
        then ok (cont (iter1, o))
        else ok (cont (iter1, out))

/-- [serac::coordinator::stocked]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.stocked_loop
  (iter : core.ops.range.Range Std.Usize) (pools : Slice coordinator.Kits)
  («name» : Option (Array Std.U8 64#usize)) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.stocked_loop.body pools «name» iter1
      out1)
    (iter, out)

/-- [serac::coordinator::stocked]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.stocked
  (pools : Slice coordinator.Kits) («name» : Option (Array Std.U8 64#usize)) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len pools
  coordinator.stocked_loop { start := 0#usize, «end» := i } pools «name» none

/-- [serac::coordinator::pool_of]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.pool_of_loop.body
  (pools : Slice coordinator.Kits) («name» : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k ← Slice.index_usize pools i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 k.name «name»
    if b
    then ok (cont (iter1, o))
    else ok (cont (iter1, out))

/-- [serac::coordinator::pool_of]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.pool_of_loop
  (iter : core.ops.range.Range Std.Usize) (pools : Slice coordinator.Kits)
  («name» : Array Std.U8 64#usize) (out : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.pool_of_loop.body pools «name» iter1
      out1)
    (iter, out)

/-- [serac::coordinator::pool_of]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.pool_of
  (pools : Slice coordinator.Kits) («name» : Array Std.U8 64#usize) :
  Result (Option Std.Usize)
  := do
  let i := Slice.len pools
  coordinator.pool_of_loop { start := 0#usize, «end» := i } pools «name» none

/-- [serac::coordinator::newest]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.newest
  (pools : Slice coordinator.Kits) (first : Bool) :
  Result (core.result.Result (Option (Array Std.U8 64#usize))
    seed_engine.Abort)
  := do
  if first
  then
    let b ← core.slice.Slice.is_empty pools
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Used)
    else
      let i := Slice.len pools
      let i1 ← i - 1#usize
      let k ← Slice.index_usize pools i1
      ok (core.result.Result.Ok (some k.name))
  else ok (core.result.Result.Ok none)

/-- [serac::coordinator::naming]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.naming_loop.body
  (items1 : Slice coordinator.Known) (pool1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let k ← Slice.index_usize items1 i
    let b ←
      core.option.Option.Insts.CoreCmpPartialEqOption.eq
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
        k.pool (some pool1)
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [serac::coordinator::naming]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.naming_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (pool1 : Array Std.U8 64#usize) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.naming_loop.body items1 pool1 iter1
      count1)
    (iter, count)

/-- [serac::coordinator::naming]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.naming
  (items1 : Slice coordinator.Known) (pool1 : Array Std.U8 64#usize) :
  Result Std.Usize
  := do
  let i := Slice.len items1
  coordinator.naming_loop { start := 0#usize, «end» := i } items1 pool1 0#usize

/-- [serac::coordinator::free_nonces]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.free_nonces_loop.body
  (items1 : Slice coordinator.Known) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let k ← Slice.index_usize items1 i
    let b : Bool ←
      if k.part = 0#usize
      then
        do
        let k1 ← Slice.index_usize items1 i
        pool.State.Insts.CoreCmpPartialEqState.eq k1.state pool.State.Free
      else ok false
    let i1 ← lift (UScalar.cast_fromBool .Usize b)
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [serac::coordinator::free_nonces]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.free_nonces_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.free_nonces_loop.body items1 iter1
      count1)
    (iter, count)

/-- [serac::coordinator::free_nonces]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.free_nonces
  (items1 : Slice coordinator.Known) : Result Std.Usize := do
  let i := Slice.len items1
  coordinator.free_nonces_loop { start := 0#usize, «end» := i } items1 0#usize

/-- [serac::coordinator::room]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.room
  (pools : Slice coordinator.Kits) (items1 : Slice coordinator.Known)
  (nonces1 : Std.Usize) :
  Result Bool
  := do
  let b ← core.slice.Slice.is_empty pools
  if b
  then ok false
  else
    let i := Slice.len pools
    let i1 ← i - 1#usize
    let last ← Slice.index_usize pools i1
    let i2 := alloc.vec.Vec.len last.free
    let i3 ← coordinator.naming items1 last.name
    let i4 ← i3 + nonces1
    let i5 ← 2#usize * i4
    ok (i2 >= i5)

/-- [serac::coordinator::stranded]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.stranded
  (item : coordinator.Known) (pools : Slice coordinator.Kits) :
  Result Bool
  := do
  let b ← pool.State.Insts.CoreCmpPartialEqState.eq item.state pool.State.Free
  if b
  then
    let b1 := core.option.Option.is_some item.pool
    if b1
    then
      let o ← coordinator.stocked pools item.pool
      ok (core.option.Option.is_none o)
    else ok false
  else ok false

/-- [serac::coordinator::drop_stranded]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.drop_stranded_loop.body
  (pools : Slice coordinator.Kits) (items1 : alloc.vec.Vec coordinator.Known)
  (dropped : alloc.vec.Vec order.Name) («at» : Std.Usize) (count : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    order.Name) × Std.Usize × Std.U64) (Std.U64 × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec order.Name)))
  := do
  let i := alloc.vec.Vec.len items1
  if «at» < i
  then
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) items1 «at»
    let b ← coordinator.stranded k pools
    if b
    then
      let (k1, items2) ← alloc.vec.Vec.swap_remove Global items1 «at»
      let dropped1 ← alloc.vec.Vec.push dropped k1.name
      let count1 ← count + 1#u64
      ok (cont (items2, dropped1, «at», count1))
    else let at1 ← «at» + 1#usize
         ok (cont (items1, dropped, at1, count))
  else ok (done (count, items1, dropped))

/-- [serac::coordinator::drop_stranded]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.drop_stranded_loop
  (items1 : alloc.vec.Vec coordinator.Known) (pools : Slice coordinator.Kits)
  (dropped : alloc.vec.Vec order.Name) («at» : Std.Usize) (count : Std.U64) :
  Result (Std.U64 × (alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    order.Name))
  := do
  loop
    (fun (items2, dropped1, at1, count1) => coordinator.drop_stranded_loop.body
      pools items2 dropped1 at1 count1)
    (items1, dropped, «at», count)

/-- [serac::coordinator::drop_stranded]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.drop_stranded
  (items1 : alloc.vec.Vec coordinator.Known) (pools : Slice coordinator.Kits)
  (dropped : alloc.vec.Vec order.Name) :
  Result (Std.U64 × (alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    order.Name))
  := do
  coordinator.drop_stranded_loop items1 pools dropped 0#usize 0#u64

/-- [serac::coordinator::idle]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.idle
  (pool1 : coordinator.Kits) (items1 : Slice coordinator.Known)
  (used : Option (Array Std.U8 64#usize)) (first : Bool) :
  Result Bool
  := do
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq
      (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8) used
      (some pool1.name)
  if b
  then ok false
  else
    if first
    then let i ← coordinator.naming items1 pool1.name
         ok (i = 0#usize)
    else alloc.vec.Vec.is_empty Global pool1.free

/-- [serac::coordinator::drop_idle]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.drop_idle_loop.body
  (items1 : Slice coordinator.Known) (used : Option (Array Std.U8 64#usize))
  (first : Bool) (pools : alloc.vec.Vec coordinator.Kits)
  (dropped : alloc.vec.Vec order.Name) («at» : Std.Usize) (count : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Kits) × (alloc.vec.Vec
    order.Name) × Std.Usize × Std.U64) (Std.U64 × (alloc.vec.Vec
    coordinator.Kits) × (alloc.vec.Vec order.Name)))
  := do
  let i ← «at» + 1#usize
  let i1 := alloc.vec.Vec.len pools
  if i < i1
  then
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Kits) pools «at»
    let b ← coordinator.idle k items1 used first
    if b
    then
      let (pool1, pools1) ← alloc.vec.Vec.remove Global pools «at»
      let i2 := alloc.vec.Vec.len pool1.free
      let i3 ← lift (UScalar.cast .U64 i2)
      let count1 ← count + i3
      let dropped1 ←
        alloc.vec.Vec.push dropped
          ({ batch := pool1.name, index := pool.WHOLE } : order.Name)
      ok (cont (pools1, dropped1, «at», count1))
    else let at1 ← «at» + 1#usize
         ok (cont (pools, dropped, at1, count))
  else ok (done (count, pools, dropped))

/-- [serac::coordinator::drop_idle]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.drop_idle_loop
  (pools : alloc.vec.Vec coordinator.Kits) (items1 : Slice coordinator.Known)
  (used : Option (Array Std.U8 64#usize)) (first : Bool)
  (dropped : alloc.vec.Vec order.Name) («at» : Std.Usize) (count : Std.U64) :
  Result (Std.U64 × (alloc.vec.Vec coordinator.Kits) × (alloc.vec.Vec
    order.Name))
  := do
  loop
    (fun (pools1, dropped1, at1, count1) => coordinator.drop_idle_loop.body
      items1 used first pools1 dropped1 at1 count1)
    (pools, dropped, «at», count)

/-- [serac::coordinator::drop_idle]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.drop_idle
  (pools : alloc.vec.Vec coordinator.Kits) (items1 : Slice coordinator.Known)
  (used : Option (Array Std.U8 64#usize)) (first : Bool)
  (dropped : alloc.vec.Vec order.Name) :
  Result (Std.U64 × (alloc.vec.Vec coordinator.Kits) × (alloc.vec.Vec
    order.Name))
  := do
  coordinator.drop_idle_loop pools items1 used first dropped 0#usize 0#u64

/-- [serac::coordinator::carry]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.carry_loop.body
  (part : Std.Usize) (count : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (names : alloc.vec.Vec order.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    coordinator.Known) × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    (alloc.vec.Vec order.Name)) ((alloc.vec.Vec order.Name) × (Slice
    coordinator.Known) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (names, items1, batches))
  | some i =>
    let k ← Slice.index_usize items1 i
    let k1 ← Slice.index_usize items1 i
    let free : Bool ←
      if k1.part = part
      then
        do
        let k2 ← Slice.index_usize items1 i
        pool.State.Insts.CoreCmpPartialEqState.eq k2.state pool.State.Free
      else ok false
    let s := alloc.vec.Vec.deref batches
    let listed ← coordinator.lists s k.name.batch
    let i1 := alloc.vec.Vec.len names
    if i1 < count
    then
      if free
      then
        if listed
        then
          let names1 ← alloc.vec.Vec.push names k.name
          let (k2, index_mut_back) ← Slice.index_mut_usize items1 i
          let s1 := index_mut_back { k2 with state := pool.State.Locked }
          ok (cont (iter1, s1, batches, names1))
        else
          let i2 := alloc.vec.Vec.len batches
          if i2 < 255#usize
          then
            let batches1 ← alloc.vec.Vec.push batches k.name.batch
            let names1 ← alloc.vec.Vec.push names k.name
            let (k2, index_mut_back) ← Slice.index_mut_usize items1 i
            let s1 := index_mut_back { k2 with state := pool.State.Locked }
            ok (cont (iter1, s1, batches1, names1))
          else ok (cont (iter1, items1, batches, names))
      else ok (cont (iter1, items1, batches, names))
    else ok (cont (iter1, items1, batches, names))

/-- [serac::coordinator::carry]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.carry_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) (part : Std.Usize)
  (count : Std.Usize) (names : alloc.vec.Vec order.Name) :
  Result ((alloc.vec.Vec order.Name) × (Slice coordinator.Known) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  loop
    (fun (iter1, items2, batches1, names1) => coordinator.carry_loop.body part
      count iter1 items2 batches1 names1)
    (iter, items1, batches, names)

/-- [serac::coordinator::carry]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.carry
  (items1 : Slice coordinator.Known)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) (part : Std.Usize)
  (count : Std.Usize) :
  Result ((alloc.vec.Vec order.Name) × (Slice coordinator.Known) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let i := Slice.len items1
  coordinator.carry_loop { start := 0#usize, «end» := i } items1 batches part
    count (alloc.vec.Vec.new order.Name)

/-- [serac::coordinator::carried]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.carried_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (items1 : Slice coordinator.Known)
  (out : alloc.vec.Vec (alloc.vec.Vec order.Name))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    coordinator.Known) × (alloc.vec.Vec (alloc.vec.Vec order.Name)) ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec (alloc.vec.Vec
    order.Name)) × (Slice coordinator.Known)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, items1))
  | some part =>
    let (v, items2, batches1) ← coordinator.carry items1 batches part count
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, items2, out1, batches1))

/-- [serac::coordinator::carried]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.carried_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (count : Std.Usize) (out : alloc.vec.Vec (alloc.vec.Vec order.Name))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec order.Name)) × (Slice
    coordinator.Known))
  := do
  loop
    (fun (iter1, items2, out1, batches1) => coordinator.carried_loop.body count
      iter1 items2 out1 batches1)
    (iter, items1, out, batches)

/-- [serac::coordinator::carried]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.carried
  (items1 : Slice coordinator.Known) (parts : Std.Usize) (count : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec order.Name)) × (Slice
    coordinator.Known))
  := do
  coordinator.carried_loop { start := 0#usize, «end» := parts } items1 count
    (alloc.vec.Vec.new (alloc.vec.Vec order.Name)) (alloc.vec.Vec.new (Array
    Std.U8 64#usize))

/-- [serac::coordinator::row]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.row_loop.body
  (columns : Slice (alloc.vec.Vec order.Name)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option order.Name)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option order.Name))) (alloc.vec.Vec (Option order.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some part =>
    let v ← Slice.index_usize columns part
    let i := alloc.vec.Vec.len v
    if k < i
    then
      let v1 ← Slice.index_usize columns part
      let n ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice order.Name)
          v1 k
      let out1 ← alloc.vec.Vec.push out (some n)
      ok (cont (iter1, out1))
    else let out1 ← alloc.vec.Vec.push out none
         ok (cont (iter1, out1))

/-- [serac::coordinator::row]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.row_loop
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (alloc.vec.Vec order.Name)) (k : Std.Usize)
  (out : alloc.vec.Vec (Option order.Name)) :
  Result (alloc.vec.Vec (Option order.Name))
  := do
  loop
    (fun (iter1, out1) => coordinator.row_loop.body columns k iter1 out1)
    (iter, out)

/-- [serac::coordinator::row]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.row
  (columns : Slice (alloc.vec.Vec order.Name)) (k : Std.Usize) :
  Result (alloc.vec.Vec (Option order.Name))
  := do
  let i := Slice.len columns
  coordinator.row_loop { start := 0#usize, «end» := i } columns k
    (alloc.vec.Vec.new (Option order.Name))

/-- [serac::coordinator::rows]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.rows_loop.body
  (columns : Slice (alloc.vec.Vec order.Name))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec (Option order.Name))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Option order.Name)))) (alloc.vec.Vec (alloc.vec.Vec (Option
    order.Name))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let v ← coordinator.row columns k
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [serac::coordinator::rows]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (columns : Slice (alloc.vec.Vec order.Name))
  (out : alloc.vec.Vec (alloc.vec.Vec (Option order.Name))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Option order.Name)))
  := do
  loop
    (fun (iter1, out1) => coordinator.rows_loop.body columns iter1 out1)
    (iter, out)

/-- [serac::coordinator::rows]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.rows
  (columns : Slice (alloc.vec.Vec order.Name)) (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Option order.Name)))
  := do
  coordinator.rows_loop { start := 0#usize, «end» := count } columns
    (alloc.vec.Vec.new (alloc.vec.Vec (Option order.Name)))

/-- [serac::coordinator::answers_of]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.answers_of_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) (holders : Slice Std.Usize)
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
    let i1 ← Slice.index_usize holders i
    let v ← Slice.index_usize answers i1
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
    let out1 ← alloc.vec.Vec.push out v1
    ok (cont (iter1, out1))

/-- [serac::coordinator::answers_of]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.answers_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (holders : Slice Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.answers_of_loop.body answers holders
      iter1 out1)
    (iter, out)

/-- [serac::coordinator::answers_of]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.answers_of
  (answers : Slice (alloc.vec.Vec Std.U8)) (holders : Slice Std.Usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  coordinator.answers_of_loop { start := 0#usize, «end» := count } answers
    holders (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [serac::coordinator::last]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.last
  (sums : alloc.vec.Vec deposits.Both) :
  Result (deposits.Both × (alloc.vec.Vec deposits.Both))
  := do
  let (o, sums1) ← alloc.vec.Vec.pop Global sums
  match o with
  | none =>
    let x ← deposits.Both.Insts.CoreDefaultDefault.default
    ok (x, sums1)
  | some x => ok (x, sums1)

/-- [serac::coordinator::hold_nonces]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.hold_nonces_loop.body
  (batch : Array Std.U8 64#usize) (count : Std.Usize)
  (pool1 : Option (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known)
  (sums : alloc.vec.Vec deposits.Both) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec deposits.Both)) ((alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec deposits.Both)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (items1, sums))
  | some i =>
    let i1 ← count - 1#usize
    let i2 ← i1 - i
    let (b, sums1) ← coordinator.last sums
    let items2 ←
      alloc.vec.Vec.push items1
        ({
           «name» := { batch, index := i2 },
           part := 0#usize,
           state := pool.State.Free,
           pool := pool1,
           sums := b
         } : coordinator.Known)
    ok (cont (iter1, items2, sums1))

/-- [serac::coordinator::hold_nonces]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.hold_nonces_loop
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (batch : Array Std.U8 64#usize)
  (count : Std.Usize) (pool1 : Option (Array Std.U8 64#usize))
  (sums : alloc.vec.Vec deposits.Both) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec deposits.Both))
  := do
  loop
    (fun (iter1, items2, sums1) => coordinator.hold_nonces_loop.body batch
      count pool1 iter1 items2 sums1)
    (iter, items1, sums)

/-- [serac::coordinator::hold_nonces]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.hold_nonces
  (items1 : alloc.vec.Vec coordinator.Known) (batch : Array Std.U8 64#usize)
  (count : Std.Usize) (pool1 : Option (Array Std.U8 64#usize))
  (sums : alloc.vec.Vec deposits.Both) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec deposits.Both))
  := do
  coordinator.hold_nonces_loop { start := 0#usize, «end» := count } items1
    batch count pool1 sums

/-- [serac::coordinator::new_pool]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.new_pool_loop.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec deposits.Both)
  (free : alloc.vec.Vec (Std.Usize × deposits.Both)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    deposits.Both) × (alloc.vec.Vec (Std.Usize × deposits.Both)))
    ((alloc.vec.Vec deposits.Both) × (alloc.vec.Vec (Std.Usize ×
    deposits.Both))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, free))
  | some i =>
    let i1 ← count - 1#usize
    let i2 ← i1 - i
    let (b, sums1) ← coordinator.last sums
    let free1 ← alloc.vec.Vec.push free (i2, b)
    ok (cont (iter1, sums1, free1))

/-- [serac::coordinator::new_pool]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.new_pool_loop
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (sums : alloc.vec.Vec deposits.Both)
  (free : alloc.vec.Vec (Std.Usize × deposits.Both)) :
  Result ((alloc.vec.Vec deposits.Both) × (alloc.vec.Vec (Std.Usize ×
    deposits.Both)))
  := do
  loop
    (fun (iter1, sums1, free1) => coordinator.new_pool_loop.body count iter1
      sums1 free1)
    (iter, sums, free)

/-- [serac::coordinator::new_pool]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.new_pool
  (batch : Array Std.U8 64#usize) (count : Std.Usize)
  (sums : alloc.vec.Vec deposits.Both) :
  Result (coordinator.Kits × (alloc.vec.Vec deposits.Both))
  := do
  let free := alloc.vec.Vec.with_capacity (Std.Usize × deposits.Both) count
  let (sums1, free1) ←
    coordinator.new_pool_loop { start := 0#usize, «end» := count } count sums
      free
  let (b, sums2) ← coordinator.last sums1
  ok ({ «name» := batch, sums := b, free := free1 }, sums2)

/-- [serac::coordinator::remove]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.remove
  (items1 : alloc.vec.Vec coordinator.Known) («name» : order.Name)
  (list : alloc.vec.Vec order.Name) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec order.Name))
  := do
  let s := alloc.vec.Vec.deref items1
  let o ← coordinator.find s «name»
  match o with
  | none => ok (items1, list)
  | some «at» =>
    let (k, items2) ← alloc.vec.Vec.swap_remove Global items1 «at»
    let list1 ← alloc.vec.Vec.push list k.name
    ok (items2, list1)

/-- [serac::coordinator::remove_locked]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.remove_locked_loop.body
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec order.Name)
  («at» : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    order.Name) × Std.Usize) ((alloc.vec.Vec coordinator.Known) ×
    (alloc.vec.Vec order.Name)))
  := do
  let i := alloc.vec.Vec.len items1
  if «at» < i
  then
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        coordinator.Known) items1 «at»
    let b ← pool.State.Insts.CoreCmpPartialEqState.eq k.state pool.State.Locked
    if b
    then
      let (k1, items2) ← alloc.vec.Vec.swap_remove Global items1 «at»
      let list1 ← alloc.vec.Vec.push list k1.name
      ok (cont (items2, list1, «at»))
    else let at1 ← «at» + 1#usize
         ok (cont (items1, list, at1))
  else ok (done (items1, list))

/-- [serac::coordinator::remove_locked]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.remove_locked_loop
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec order.Name)
  («at» : Std.Usize) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec order.Name))
  := do
  loop
    (fun (items2, list1, at1) => coordinator.remove_locked_loop.body items2
      list1 at1)
    (items1, list, «at»)

/-- [serac::coordinator::remove_locked]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.remove_locked
  (items1 : alloc.vec.Vec coordinator.Known) (list : alloc.vec.Vec order.Name)
  :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec order.Name))
  := do
  coordinator.remove_locked_loop items1 list 0#usize

/-- [serac::coordinator::hold]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.hold
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (batch : Array Std.U8 64#usize) (names : Slice (Option order.Name))
  (void : Bool) (k : Std.Usize) (part : Std.Usize) :
  Result (order.Name × (alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec
    order.Name))
  := do
  let i := Slice.len names
  let stages ← i - 1#usize
  let old ← Slice.index_usize names part
  let i1 ← k * stages
  let i2 ← i1 + part
  let i3 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i2 1#usize
  let i4 ← i3 - 1#usize
  let «name» ←
    lift (core.option.Option.unwrap_or old ({ batch, index := i4 } :
      order.Name))
  let b := core.option.Option.is_none old
  let items2 ←
    if b
    then
      do
      let b1 ← deposits.Both.Insts.CoreDefaultDefault.default
      alloc.vec.Vec.push items1
        ({ «name», part, state := pool.State.Free, pool := none, sums := b1 } :
        coordinator.Known)
    else ok items1
  if void
  then
    if part > 0#usize
    then
      let (items3, spent1) ← coordinator.remove items2 «name» spent
      ok («name», items3, spent1)
    else
      let s := alloc.vec.Vec.deref items2
      let o ← coordinator.find s «name»
      match o with
      | none => ok («name», items2, spent)
      | some «at» =>
        let (k1, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            coordinator.Known) items2 «at»
        let items3 := index_mut_back { k1 with state := pool.State.Free }
        ok («name», items3, spent)
  else
    let s := alloc.vec.Vec.deref items2
    let o ← coordinator.find s «name»
    match o with
    | none => ok («name», items2, spent)
    | some «at» =>
      let (k1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          coordinator.Known) items2 «at»
      let items3 :=
        index_mut_back { k1 with state := (pool.State.Bound batch k) }
      ok («name», items3, spent)

/-- [serac::coordinator::hold_parts]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.hold_parts_loop.body
  (batch : Array Std.U8 64#usize) (names : Slice (Option order.Name))
  (void : Bool) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (out : alloc.vec.Vec order.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec order.Name) × (alloc.vec.Vec
    order.Name)) ((alloc.vec.Vec order.Name) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec order.Name)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, items1, spent))
  | some part =>
    let (n, items2, spent1) ←
      coordinator.hold items1 spent batch names void k part
    let out1 ← alloc.vec.Vec.push out n
    ok (cont (iter1, items2, spent1, out1))

/-- [serac::coordinator::hold_parts]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.hold_parts_loop
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (batch : Array Std.U8 64#usize) (names : Slice (Option order.Name))
  (void : Bool) (k : Std.Usize) (out : alloc.vec.Vec order.Name) :
  Result ((alloc.vec.Vec order.Name) × (alloc.vec.Vec coordinator.Known) ×
    (alloc.vec.Vec order.Name))
  := do
  loop
    (fun (iter1, items2, spent1, out1) => coordinator.hold_parts_loop.body
      batch names void k iter1 items2 spent1 out1)
    (iter, items1, spent, out)

/-- [serac::coordinator::hold_parts]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.hold_parts
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (batch : Array Std.U8 64#usize) (names : Slice (Option order.Name))
  (void : Bool) (k : Std.Usize) :
  Result ((alloc.vec.Vec order.Name) × (alloc.vec.Vec coordinator.Known) ×
    (alloc.vec.Vec order.Name))
  := do
  let i := Slice.len names
  coordinator.hold_parts_loop { start := 0#usize, «end» := i } items1 spent
    batch names void k (alloc.vec.Vec.new order.Name)

/-- [serac::coordinator::hold_all]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.hold_all_loop.body
  (batch : Array Std.U8 64#usize)
  (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (seen : Slice (Bool × (alloc.vec.Vec Std.U32)))
  (new : alloc.vec.Vec coordinator.Ready) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    coordinator.Known) × (alloc.vec.Vec order.Name) × (Slice (Bool ×
    (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec coordinator.Ready))
    ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec coordinator.Known) ×
    (alloc.vec.Vec order.Name) × (Slice (Bool × (alloc.vec.Vec Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (new, items1, spent, seen))
  | some k =>
    let (void, _) ← Slice.index_usize seen k
    let v ← Slice.index_usize order1 k
    let s := alloc.vec.Vec.deref v
    let (names, items2, spent1) ←
      coordinator.hold_parts items1 spent batch s void k
    if void
    then ok (cont (iter1, items2, spent1, seen, new))
    else
      let ((b, v1), index_mut_back) ← Slice.index_mut_usize seen k
      let (difference, v2) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U32) v1
      let new1 ←
        alloc.vec.Vec.push new ({ batch, k, names, difference } :
          coordinator.Ready)
      let s1 := index_mut_back (b, v2)
      ok (cont (iter1, items2, spent1, s1, new1))

/-- [serac::coordinator::hold_all]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.hold_all_loop
  (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (batch : Array Std.U8 64#usize)
  (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (seen : Slice (Bool × (alloc.vec.Vec Std.U32)))
  (new : alloc.vec.Vec coordinator.Ready) :
  Result ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec coordinator.Known)
    × (alloc.vec.Vec order.Name) × (Slice (Bool × (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, items2, spent1, seen1, new1) => coordinator.hold_all_loop.body
      batch order1 iter1 items2 spent1 seen1 new1)
    (iter, items1, spent, seen, new)

/-- [serac::coordinator::hold_all]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.hold_all
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (batch : Array Std.U8 64#usize)
  (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (seen : Slice (Bool × (alloc.vec.Vec Std.U32))) :
  Result ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec coordinator.Known)
    × (alloc.vec.Vec order.Name) × (Slice (Bool × (alloc.vec.Vec Std.U32))))
  := do
  let i := Slice.len order1
  coordinator.hold_all_loop { start := 0#usize, «end» := i } items1 spent batch
    order1 seen (alloc.vec.Vec.new coordinator.Ready)

/-- [serac::coordinator::pour]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.pour_loop.body
  («from» : alloc.vec.Vec coordinator.Ready)
  («to» : alloc.vec.Vec coordinator.Ready) :
  Result (ControlFlow ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready)) ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready)))
  := do
  let (o, from1) ← alloc.vec.Vec.pop Global «from»
  match o with
  | none => ok (done (from1, «to»))
  | some ready =>
    let to1 ← alloc.vec.Vec.push «to» ready
    ok (cont (from1, to1))

/-- [serac::coordinator::pour]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.pour_loop
  («from» : alloc.vec.Vec coordinator.Ready)
  («to» : alloc.vec.Vec coordinator.Ready) :
  Result ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready))
  := do
  loop
    (fun (from1, to1) => coordinator.pour_loop.body from1 to1)
    («from», «to»)

/-- [serac::coordinator::pour]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.pour
  («from» : alloc.vec.Vec coordinator.Ready)
  («to» : alloc.vec.Vec coordinator.Ready) :
  Result ((alloc.vec.Vec coordinator.Ready) × (alloc.vec.Vec
    coordinator.Ready))
  := do
  coordinator.pour_loop «from» «to»

/-- [serac::coordinator::list_made]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.list_made_loop.body
  (batch : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (dropped : alloc.vec.Vec order.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    order.Name)) (alloc.vec.Vec order.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dropped)
  | some index =>
    let dropped1 ← alloc.vec.Vec.push dropped ({ batch, index } : order.Name)
    ok (cont (iter1, dropped1))

/-- [serac::coordinator::list_made]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.list_made_loop
  (iter : core.ops.range.Range Std.Usize) (dropped : alloc.vec.Vec order.Name)
  (batch : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec order.Name)
  := do
  loop
    (fun (iter1, dropped1) => coordinator.list_made_loop.body batch iter1
      dropped1)
    (iter, dropped)

/-- [serac::coordinator::list_made]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.list_made
  (dropped : alloc.vec.Vec order.Name) (batch : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result (alloc.vec.Vec order.Name)
  := do
  let dropped1 ←
    coordinator.list_made_loop { start := 0#usize, «end» := count } dropped
      batch
  alloc.vec.Vec.push dropped1 ({ batch, index := pool.WHOLE } : order.Name)

/-- [serac::coordinator::made]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.made
  (task : order.Task) (stages : Std.Usize) : Result Std.Usize := do
  match task with
  | order.Task.Attempts _ names => let i := alloc.vec.Vec.len names
                                   stages * i
  | order.Task.Nonces count _ => ok count
  | order.Task.Kits _ => ok 0#usize

/-- [serac::coordinator::closes]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.closes_loop.body
  (out : Slice (alloc.vec.Vec Std.U8))
  (closing : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize))
  (told : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)) :
  Result (ControlFlow ((Slice (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec ((Array
    Std.U8 64#usize) × Std.Usize)) × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    Std.Usize))) ((Slice (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec ((Array
    Std.U8 64#usize) × Std.Usize)) × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    Std.Usize))))
  := do
  let v ← Slice.index_usize out 0#usize
  let i := alloc.vec.Vec.len v
  let i1 ← party.MOST_ENTRIES - 4#usize
  let i2 ← party.ENTRY * i1
  if i < i2
  then
    let (o, closing1) ← alloc.vec.Vec.pop Global closing
    match o with
    | none => ok (done (out, closing1, told))
    | some p =>
      let (batch, k) := p
      let out1 ← coordinator.heads out party.CLOSE batch k
      let told1 ← alloc.vec.Vec.push told p
      ok (cont (out1, closing1, told1))
  else ok (done (out, closing, told))

/-- [serac::coordinator::closes]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.closes_loop
  (out : Slice (alloc.vec.Vec Std.U8))
  (closing : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize))
  (told : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)) :
  Result ((Slice (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × Std.Usize)) × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    Std.Usize)))
  := do
  loop
    (fun (out1, closing1, told1) => coordinator.closes_loop.body out1 closing1
      told1)
    (out, closing, told)

/-- [serac::coordinator::closes]:
    Source: 'serac/src/coordinator.rs' -/
@[reducible]
def _root_.serac.coordinator.closes
  (out : Slice (alloc.vec.Vec Std.U8))
  (closing : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize))
  (told : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.Usize)) :
  Result ((Slice (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × Std.Usize)) × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    Std.Usize)))
  := do
  coordinator.closes_loop out closing told

/-- [serac::coordinator::replies]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.replies_loop.body
  (live : coordinator.Live) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize out i
    let v1 ← coordinator.head v party.REPLY live.of.batch live.of.k
    let out1 := index_mut_back v1
    let (v2, index_mut_back1) ← Slice.index_mut_usize out1 i
    let s := alloc.vec.Vec.deref live.common
    let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s
    let b ← alloc.vec.Vec.is_empty Global live.private
    let out2 ←
      if b
      then ok (index_mut_back1 v3)
      else
        do
        let out3 := index_mut_back1 v3
        let (v4, index_mut_back2) ← Slice.index_mut_usize out3 i
        let v5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) live.private i
        let s1 := alloc.vec.Vec.deref v5
        let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s1
        ok (index_mut_back2 v6)
    let (v4, index_mut_back2) ← Slice.index_mut_usize out2 i
    let v5 ← coordinator.head v4 party.NEXT live.of.batch live.of.k
    let s1 := index_mut_back2 v5
    ok (cont (iter1, s1))

/-- [serac::coordinator::replies]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.replies_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (live : coordinator.Live) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.replies_loop.body live iter1 out1)
    (iter, out)

/-- [serac::coordinator::replies]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.replies
  (out : Slice (alloc.vec.Vec Std.U8)) (live : coordinator.Live) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len out
  coordinator.replies_loop { start := 0#usize, «end» := i } out live

/-- [serac::coordinator::append]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.append_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U8))) (Slice (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize out i
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v bytes
    let s := index_mut_back v1
    ok (cont (iter1, s))

/-- [serac::coordinator::append]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.append_loop
  (iter : core.ops.range.Range Std.Usize) (out : Slice (alloc.vec.Vec Std.U8))
  (bytes : Slice Std.U8) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.append_loop.body bytes iter1 out1)
    (iter, out)

/-- [serac::coordinator::append]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.append
  (out : Slice (alloc.vec.Vec Std.U8)) (bytes : Slice Std.U8) :
  Result (Slice (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len out
  coordinator.append_loop { start := 0#usize, «end» := i } out bytes

/-- [serac::coordinator::source]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.source
  (items1 : Slice coordinator.Known) (pools : Slice coordinator.Kits)
  (live : coordinator.Live) :
  Result (Option Std.Usize)
  := do
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice order.Name)
      live.of.names 0#usize
  let o ← coordinator.find items1 n
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let k ← Slice.index_usize items1 val
    coordinator.stocked pools k.pool
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.Usize residual

/-- [serac::coordinator::draw_kit]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.draw_kit
  (items1 : Slice coordinator.Known) (pools : Slice coordinator.Kits)
  (live : coordinator.Live) :
  Result ((Option (order.Name × deposits.Both)) × (Slice coordinator.Kits))
  := do
  let o ← coordinator.source items1 pools live
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (k, index_mut_back) ← Slice.index_mut_usize pools val
    let (o1, v) ← alloc.vec.Vec.pop Global k.free
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (index, sums) := val1
      let pools1 := index_mut_back { k with free := v }
      let k1 ← Slice.index_usize pools1 val
      ok (some ({ batch := k1.name, index }, sums), pools1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (order.Name × deposits.Both) residual
      let pools1 := index_mut_back { k with free := v }
      ok (o2, pools1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (order.Name × deposits.Both) residual
    ok (o1, pools)

/-- [serac::coordinator::spend]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.spend
  (items1 : alloc.vec.Vec coordinator.Known) (spent : alloc.vec.Vec order.Name)
  (live : coordinator.Live) (stages : Std.Usize) :
  Result ((alloc.vec.Vec coordinator.Known) × (alloc.vec.Vec order.Name) ×
    coordinator.Live)
  := do
  let s := alloc.vec.Vec.deref items1
  let i ← stages + 1#usize
  let i1 ← live.sent % i
  let n ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice order.Name)
      live.of.names i1
  let o ← coordinator.find s n
  match o with
  | none => ok (items1, spent, live)
  | some «at» =>
    let (item, items2) ← alloc.vec.Vec.swap_remove Global items1 «at»
    if item.part > 0#usize
    then
      let spent1 ← alloc.vec.Vec.push spent item.name
      ok (items2, spent1, { live with nonce := item.sums })
    else ok (items2, spent, { live with nonce := item.sums })

/-- [serac::coordinator::gone]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.gone_loop.body
  (items1 : Slice coordinator.Known) (names : Slice order.Name)
  (iter : core.ops.range.Range Std.Usize) (list : alloc.vec.Vec order.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    order.Name)) (alloc.vec.Vec order.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done list)
  | some i =>
    let n ← Slice.index_usize names i
    let o1 ← coordinator.find items1 n
    let b := core.option.Option.is_none o1
    if b
    then
      let n1 ← Slice.index_usize names i
      let list1 ← alloc.vec.Vec.push list n1
      ok (cont (iter1, list1))
    else ok (cont (iter1, list))

/-- [serac::coordinator::gone]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.gone_loop
  (iter : core.ops.range.Range Std.Usize) (items1 : Slice coordinator.Known)
  (names : Slice order.Name) (list : alloc.vec.Vec order.Name) :
  Result (alloc.vec.Vec order.Name)
  := do
  loop
    (fun (iter1, list1) => coordinator.gone_loop.body items1 names iter1 list1)
    (iter, list)

/-- [serac::coordinator::gone]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.gone
  (items1 : Slice coordinator.Known) (names : Slice order.Name)
  (list : alloc.vec.Vec order.Name) :
  Result (alloc.vec.Vec order.Name)
  := do
  let i := Slice.len names
  coordinator.gone_loop { start := 0#usize, «end» := i } items1 names list

/-- [serac::coordinator::wholes]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.wholes_loop.body
  (names : Slice order.Name) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let n ← Slice.index_usize names i
    let i1 ← lift (UScalar.cast_fromBool .Usize (n.index = pool.WHOLE))
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [serac::coordinator::wholes]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.wholes_loop
  (iter : core.ops.range.Range Std.Usize) (names : Slice order.Name)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.wholes_loop.body names iter1 count1)
    (iter, count)

/-- [serac::coordinator::wholes]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.wholes (names : Slice order.Name) : Result Std.Usize := do
  let i := Slice.len names
  coordinator.wholes_loop { start := 0#usize, «end» := i } names 0#usize

/-- [serac::coordinator::kits_left]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.kits_left_loop.body
  (pools : Slice coordinator.Kits) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some i =>
    let k ← Slice.index_usize pools i
    let i1 := alloc.vec.Vec.len k.free
    let count1 ← count + i1
    ok (cont (iter1, count1))

/-- [serac::coordinator::kits_left]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.kits_left_loop
  (iter : core.ops.range.Range Std.Usize) (pools : Slice coordinator.Kits)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => coordinator.kits_left_loop.body pools iter1 count1)
    (iter, count)

/-- [serac::coordinator::kits_left]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.kits_left
  (pools : Slice coordinator.Kits) : Result Std.Usize := do
  let i := Slice.len pools
  coordinator.kits_left_loop { start := 0#usize, «end» := i } pools 0#usize

/-- [serac::coordinator::sent]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.sent
  (limits : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (step : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let b ←
    profile.Kind.Insts.CoreCmpPartialEqKind.eq limits.profile.kind
      profile.Kind.Second
  if b
  then view.Limits.sent_bytes limits parts step j
  else
    if step <= limits.profile.cores.stages
    then view.Limits.sent_bytes limits parts step j
    else
      let i ← limits.profile.cores.stages + 1#usize
      if step = i
      then answer.OPEN
      else answer.answer_bytes limits.profile.t

/-- [serac::coordinator::lengths]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.lengths_loop.body
  (limits : view.Limits) (live : coordinator.Live) (due : Bool)
  (signers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × Std.Usize))) (alloc.vec.Vec (Std.Usize × Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← lift (UScalar.cast_fromBool .Usize due)
    let s := alloc.vec.Vec.deref live.view.parts
    let i1 ← Slice.index_usize signers j
    let i2 ← view.Limits.sent_bytes limits s 0#usize i1
    let second ← i * i2
    let s1 := alloc.vec.Vec.deref live.view.parts
    let i3 ← Slice.index_usize signers j
    let i4 ← coordinator.sent limits s1 live.sent i3
    let out1 ← alloc.vec.Vec.push out (i4, second)
    ok (cont (iter1, out1))

/-- [serac::coordinator::lengths]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.lengths_loop
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  (live : coordinator.Live) (due : Bool) (signers : Slice Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, out1) => coordinator.lengths_loop.body limits live due signers
      iter1 out1)
    (iter, out)

/-- [serac::coordinator::lengths]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.lengths
  (limits : view.Limits) (live : coordinator.Live) (due : Bool)
  (signers : Slice Std.Usize) :
  Result (alloc.vec.Vec (Std.Usize × Std.Usize))
  := do
  let i := Slice.len signers
  coordinator.lengths_loop { start := 0#usize, «end» := i } limits live due
    signers (alloc.vec.Vec.new (Std.Usize × Std.Usize))

/-- [serac::coordinator::fit]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.fit_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8))
  (lengths : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize answers j
    let i := alloc.vec.Vec.len v
    let (i1, _) ← Slice.index_usize lengths j
    let (_, i2) ← Slice.index_usize lengths j
    let i3 ← i1 + i2
    ok (cont (iter1, good && (i = i3)))

/-- [serac::coordinator::fit]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.fit_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (lengths : Slice (Std.Usize × Std.Usize)) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.fit_loop.body answers lengths iter1
      good1)
    (iter, good)

/-- [serac::coordinator::fit]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.fit
  (answers : Slice (alloc.vec.Vec Std.U8))
  (lengths : Slice (Std.Usize × Std.Usize)) :
  Result Bool
  := do
  let i := Slice.len answers
  let i1 := Slice.len lengths
  if i != i1
  then ok false
  else
    let i2 := Slice.len answers
    coordinator.fit_loop { start := 0#usize, «end» := i2 } answers lengths true

/-- [serac::coordinator::cut]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.cut_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8))
  (lengths : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (more : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (own, more))
  | some j =>
    let v ← Slice.index_usize answers j
    let (i, _) ← Slice.index_usize lengths j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := i }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let own1 ← alloc.vec.Vec.push own v1
    let v2 ← Slice.index_usize answers j
    let (i1, _) ← Slice.index_usize lengths j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v2 { start := i1 }
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let more1 ← alloc.vec.Vec.push more v3
    ok (cont (iter1, own1, more1))

/-- [serac::coordinator::cut]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.cut_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (lengths : Slice (Std.Usize × Std.Usize))
  (own : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (more : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, own1, more1) => coordinator.cut_loop.body answers lengths
      iter1 own1 more1)
    (iter, own, more)

/-- [serac::coordinator::cut]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.cut
  (answers : Slice (alloc.vec.Vec Std.U8))
  (lengths : Slice (Std.Usize × Std.Usize)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len answers
  coordinator.cut_loop { start := 0#usize, «end» := i } answers lengths
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U8))

/-- [serac::coordinator::xor]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.xor_loop.body
  (part : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize part i
    let i2 ← Slice.index_usize sum i
    let i3 ← lift (i2 ^^^ i1)
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [serac::coordinator::xor]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.xor_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U8)
  (part : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, sum1) => coordinator.xor_loop.body part iter1 sum1)
    (iter, sum)

/-- [serac::coordinator::xor]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.xor
  (sum : Slice Std.U8) (part : Slice Std.U8) : Result (Slice Std.U8) := do
  let i := Slice.len sum
  coordinator.xor_loop { start := 0#usize, «end» := i } sum part

/-- [serac::coordinator::add_top]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.add_top_loop.body
  (limits : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (j : Std.Usize) (answer1 : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (top : Slice Std.U8)
  («at» : Std.Usize) («to» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8) ×
    Std.Usize × Std.Usize) (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some b =>
    let t ← Slice.index_usize parts b
    let size ← view.Limits.top_bytes limits t
    let (_, _, i) ← Slice.index_usize parts b
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    let (top1, at1) ←
      if i2 = 1#u32
      then
        do
        let i3 ← «to» + size
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) top
            { start := «to», «end» := i3 }
        let i4 ← «at» + size
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) answer1
            { start := «at», «end» := i4 }
        let s2 ← coordinator.xor s s1
        let at2 ← «at» + size
        let top2 := index_mut_back s2
        ok (top2, at2)
      else ok (top, «at»)
    let to1 ← «to» + size
    ok (cont (iter1, top1, at1, to1))

/-- [serac::coordinator::add_top]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.add_top_loop
  (iter : core.ops.range.Range Std.Usize) (top : Slice Std.U8)
  (limits : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (j : Std.Usize) (answer1 : Slice Std.U8) («at» : Std.Usize)
  («to» : Std.Usize) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, top1, at1, to1) => coordinator.add_top_loop.body limits parts
      j answer1 iter1 top1 at1 to1)
    (iter, top, «at», «to»)

/-- [serac::coordinator::add_top]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.add_top
  (top : Slice Std.U8) (limits : view.Limits)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize)
  (answer1 : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len parts
  coordinator.add_top_loop { start := 0#usize, «end» := i } top limits parts j
    answer1 0#usize 0#usize

/-- [serac::coordinator::tops]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.tops_loop.body
  (limits : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (signers : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (top : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done top)
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut top)
    let i ← Slice.index_usize signers j
    let v ← Slice.index_usize answers j
    let s1 := alloc.vec.Vec.deref v
    let s2 ← coordinator.add_top s limits parts i s1
    let top1 := deref_mut_back s2
    ok (cont (iter1, top1))

/-- [serac::coordinator::tops]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.tops_loop
  (iter : core.ops.range.Range Std.Usize) (limits : view.Limits)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (top : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, top1) => coordinator.tops_loop.body limits parts signers
      answers iter1 top1)
    (iter, top)

/-- [serac::coordinator::tops]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.tops
  (limits : view.Limits) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (signers : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← view.Limits.reply_bytes limits parts 0#usize
  let top ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 := Slice.len answers
  coordinator.tops_loop { start := 0#usize, «end» := i1 } limits parts signers
    answers top

/-- [serac::coordinator::opens]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.opens_loop.body
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (places : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done places)
  | some b =>
    let (_, _, i) ← Slice.index_usize parts b
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← lift (UScalar.cast .Usize i2)
    let (_, i4, _) ← Slice.index_usize parts b
    let i5 ← i3 * i4
    let places1 ← places + i5
    ok (cont (iter1, places1))

/-- [serac::coordinator::opens]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.opens_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize)
  (places : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, places1) => coordinator.opens_loop.body parts j iter1 places1)
    (iter, places)

/-- [serac::coordinator::opens]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.opens
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i := Slice.len parts
  coordinator.opens_loop { start := 0#usize, «end» := i } parts j 0#usize

/-- [serac::coordinator::add]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.add_loop.body
  (part : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize sum i
    let i2 ← Slice.index_usize part i
    let i3 ← mldsa.ring.add i1 i2
    let s ← Slice.update sum i i3
    ok (cont (iter1, s))

/-- [serac::coordinator::add]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.add_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Slice Std.U32)
  (part : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sum1) => coordinator.add_loop.body part iter1 sum1)
    (iter, sum)

/-- [serac::coordinator::add]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.add
  (sum : Slice Std.U32) (part : Slice Std.U32) : Result (Slice Std.U32) := do
  let i := Slice.len sum
  coordinator.add_loop { start := 0#usize, «end» := i } sum part

/-- [serac::coordinator::add_blocks]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.add_blocks_loop.body
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize)
  (values : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sums : Slice Std.U32) («at» : Std.Usize) («to» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32) ×
    Std.Usize × Std.Usize) (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some b =>
    let (_, size, _) ← Slice.index_usize parts b
    let (_, _, i) ← Slice.index_usize parts b
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    let (sums1, at1) ←
      if i2 = 1#u32
      then
        do
        let i3 ← «to» + size
        let (s, index_mut_back) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) sums
            { start := «to», «end» := i3 }
        let i4 ← «at» + size
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U32) values { start := «at», «end» := i4 }
        let s2 ← coordinator.add s s1
        let at2 ← «at» + size
        let sums2 := index_mut_back s2
        ok (sums2, at2)
      else ok (sums, «at»)
    let to1 ← «to» + size
    ok (cont (iter1, sums1, at1, to1))

/-- [serac::coordinator::add_blocks]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.add_blocks_loop
  (iter : core.ops.range.Range Std.Usize) (sums : Slice Std.U32)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (j : Std.Usize)
  (values : alloc.vec.Vec Std.U32) («at» : Std.Usize) («to» : Std.Usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, sums1, at1, to1) => coordinator.add_blocks_loop.body parts j
      values iter1 sums1 at1 to1)
    (iter, sums, «at», «to»)

/-- [serac::coordinator::add_blocks]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.add_blocks
  (sums : Slice Std.U32) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (j : Std.Usize) (answer1 : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32))
  := do
  let places ← coordinator.opens parts j
  let i ← seed_engine.wire.bytes places 23#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) answer1 { «end» := i }
  let r ← seed_engine.wire.take_residues s places
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len parts
    let sums1 ←
      coordinator.add_blocks_loop { start := 0#usize, «end» := i1 } sums parts
        j val 0#usize 0#usize
    ok (core.result.Result.Ok (), sums1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sums)

/-- [serac::coordinator::blocks]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.blocks_loop.body
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (sums : alloc.vec.Vec Std.U32)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let i ← Slice.index_usize signers j
    let v ← Slice.index_usize answers j
    let s1 := alloc.vec.Vec.deref v
    let (r, s2) ← coordinator.add_blocks s parts i s1
    let b ← core.result.Result.is_ok r
    let sums1 := deref_mut_back s2
    ok (cont (iter1, sums1, good && b))

/-- [serac::coordinator::blocks]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.blocks_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (sums : alloc.vec.Vec Std.U32)
  (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.blocks_loop.body parts signers
      answers iter1 sums1 good1)
    (iter, sums, good)

/-- [serac::coordinator::blocks]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.blocks
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let sums ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  let i := Slice.len answers
  let (sums1, good) ←
    coordinator.blocks_loop { start := 0#usize, «end» := i } parts signers
      answers sums true
  let s := alloc.vec.Vec.deref sums1
  let out ← seed_engine.wire.put_values (alloc.vec.Vec.new Std.U8) s 23#usize
  if good
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::coordinator::add_mask]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.add_mask
  (d : Std.U64) (parts : Slice (Std.Usize × Std.Usize × Std.U32))
  (j : Std.Usize) (answer1 : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × Std.U64)
  := do
  let i ← coordinator.opens parts j
  let «at» ← seed_engine.wire.bytes i 23#usize
  let i1 ← «at» + 7#usize
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) answer1 { start := «at», «end» := i1 }
  let r ← seed_engine.prime.take s 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) val
        0#usize
    let d1 ← seed_engine.prime.add d i2
    ok (core.result.Result.Ok (), d1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, d)

/-- [serac::coordinator::masked]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.masked_loop.body
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (d : Std.U64) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Bool)
    (Std.U64 × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, good))
  | some j =>
    let i ← Slice.index_usize signers j
    let v ← Slice.index_usize answers j
    let s := alloc.vec.Vec.deref v
    let (r, d1) ← coordinator.add_mask d parts i s
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, d1, good && b))

/-- [serac::coordinator::masked]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.masked_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (d : Std.U64) (good : Bool) :
  Result (Std.U64 × Bool)
  := do
  loop
    (fun (iter1, d1, good1) => coordinator.masked_loop.body parts signers
      answers iter1 d1 good1)
    (iter, d, good)

/-- [serac::coordinator::masked]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.masked
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result Std.U64 seed_engine.Abort)
  := do
  let i := Slice.len answers
  let (d, good) ←
    coordinator.masked_loop { start := 0#usize, «end» := i } parts signers
      answers 0#u64 true
  if good
  then ok (core.result.Result.Ok d)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::coordinator::add_tag]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.add_tag
  (sums : Slice (seed_engine.fq.F × seed_engine.k.K)) (v : Std.Usize)
  (part : Slice Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice
    (seed_engine.fq.F × seed_engine.k.K)))
  := do
  let (f, _) ← Slice.index_usize sums v
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) part { «end» := 32#usize }
  let r ← seed_engine.wire.take_f s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let f1 ← seed_engine.fq.F.plus f val
    let (_, k) ← Slice.index_usize sums v
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) part
        { start := 32#usize }
    let k1 ← seed_engine.k.K.decode s1
    let k2 ← seed_engine.k.K.plus k k1
    let sums1 ← Slice.update sums v (f1, k2)
    ok (core.result.Result.Ok (), sums1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, sums)

/-- [serac::coordinator::add_tags]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.add_tags_loop.body
  (j : Std.Usize) (terms : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (seed_engine.fq.F × seed_engine.k.K)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    (seed_engine.fq.F × seed_engine.k.K)) × Bool) (Bool × (Slice
    (seed_engine.fq.F × seed_engine.k.K))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (good, sums))
  | some o1 =>
    let v ← if o1 < j
            then ok o1
            else o1 + 1#usize
    let i ← 64#usize * o1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) terms
        { start := i }
    let (r, sums1) ← coordinator.add_tag sums v s
    let b ← core.result.Result.is_ok r
    ok (cont (iter1, sums1, good && b))

/-- [serac::coordinator::add_tags]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.add_tags_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (seed_engine.fq.F × seed_engine.k.K)) (j : Std.Usize)
  (terms : Slice Std.U8) (good : Bool) :
  Result (Bool × (Slice (seed_engine.fq.F × seed_engine.k.K)))
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.add_tags_loop.body j terms iter1
      sums1 good1)
    (iter, sums, good)

/-- [serac::coordinator::add_tags]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.add_tags
  (sums : Slice (seed_engine.fq.F × seed_engine.k.K)) (j : Std.Usize)
  (terms : Slice Std.U8) :
  Result (Bool × (Slice (seed_engine.fq.F × seed_engine.k.K)))
  := do
  let i := Slice.len sums
  let i1 ← i - 1#usize
  coordinator.add_tags_loop { start := 0#usize, «end» := i1 } sums j terms true

/-- [serac::coordinator::tags]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.tags_loop0.body
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (seed_engine.fq.F × seed_engine.k.K)) × Bool) ((alloc.vec.Vec
    (seed_engine.fq.F × seed_engine.k.K)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, good))
  | some j =>
    let i ← Slice.index_usize signers j
    let i1 ← coordinator.opens parts i
    let i2 ← seed_engine.wire.bytes i1 23#usize
    let «at» ← i2 + 7#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let v ← Slice.index_usize answers j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «at» }
    let (b, s2) ← coordinator.add_tags s j s1
    let sums1 := deref_mut_back s2
    ok (cont (iter1, sums1, good && b))

/-- [serac::coordinator::tags]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.tags_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) (good : Bool) :
  Result ((alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K)) × Bool)
  := do
  loop
    (fun (iter1, sums1, good1) => coordinator.tags_loop0.body parts signers
      answers iter1 sums1 good1)
    (iter, sums, good)

/-- [serac::coordinator::tags]: loop body 1:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.tags_loop1.body
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some v =>
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out v
    let (f, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.fq.F × seed_engine.k.K)) sums v
    let v2 ← seed_engine.wire.put_f v1 f
    let (_, k) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.fq.F × seed_engine.k.K)) sums v
    let out1 := index_mut_back v2
    let (v3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out1 v
    let v4 ← seed_engine.k.K.encode k v3
    let out2 := index_mut_back1 v4
    ok (cont (iter1, out2))

/-- [serac::coordinator::tags]: loop 1:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.tags_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (seed_engine.fq.F × seed_engine.k.K))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.tags_loop1.body sums iter1 out1)
    (iter, out)

/-- [serac::coordinator::tags]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.tags
  (parts : Slice (Std.Usize × Std.Usize × Std.U32)) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let t := Slice.len answers
  let sums ←
    alloc.vec.from_elem (BuiltinClone (seed_engine.fq.F × seed_engine.k.K))
      (seed_engine.fq.F.ZERO, seed_engine.k.K.ZERO) t
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) t
  let (sums1, good) ←
    coordinator.tags_loop0 { start := 0#usize, «end» := t } parts signers
      answers sums true
  let out1 ← coordinator.tags_loop1 { start := 0#usize, «end» := t } sums1 out
  if good
  then ok (core.result.Result.Ok out1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::new]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.new
  (group : key.Group) (terms : seed_engine.keys.Terms) (signers : Std.U32) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  let i ← 1#u32 <<< group.profile.cores.n
  let i1 ← i - 1#u32
  let roles ← profile.Profile.roles group.profile signers i1 0#usize
  let s := alloc.vec.Vec.deref group.pk
  let key1 ←
    mldsa.verify.PublicKey.with_matrix mldsa.params.Set.MlDsa65 s group.a
      group.tr
  let b := core.option.Option.is_none roles
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let b1 ← profile.Profile.fits group.profile terms
    if b1
    then
      let b2 ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
          group.holders terms.holders
      if b2
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        match key1 with
        | none => ok (core.result.Result.Err seed_engine.Abort.Order)
        | some key2 =>
          let g ← key.Group.Insts.CoreCloneClone.clone group
          let l ← view.Limits.new group.profile
          let c ← coordinator.Counts.Insts.CoreDefaultDefault.default
          ok (core.result.Result.Ok
            {
              group := g,
              key := key2,
              terms,
              limits := l,
              signers,
              turn := 0#usize,
              items := (alloc.vec.Vec.new coordinator.Known),
              pools := (alloc.vec.Vec.new coordinator.Kits),
              spent := (alloc.vec.Vec.new order.Name),
              dropped := (alloc.vec.Vec.new order.Name),
              asked := (0#usize, 0#usize),
              ready := (alloc.vec.Vec.new coordinator.Ready),
              work := none,
              message := none,
              current := none,
              ahead := none,
              ahead_due := false,
              waits := false,
              closing :=
                (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
              told := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
              named := none,
              look_ahead := true,
              counts := c
            })
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::first]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.first
  (self : coordinator.Coordinator) : Result Bool := do
  profile.Kind.Insts.CoreCmpPartialEqKind.eq self.group.profile.kind
    profile.Kind.First

/-- [serac::coordinator::{serac::coordinator::Coordinator}::retell]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.retell
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.named
  let v ←
    match o with
    | none => ok self.dropped
    | some kit => alloc.vec.Vec.push self.dropped kit
  let (v1, v2) ← alloc.vec.Vec.append Global self.closing self.told
  ok { self with dropped := v, closing := v1, told := v2, named := o1 }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::close]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.close
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result coordinator.Coordinator
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.items)
  let s1 ←
    coordinator.set s (pool.State.Bound live.of.batch live.of.k)
      pool.State.Free
  let v ← alloc.vec.Vec.push self.closing (live.of.batch, live.of.k)
  let v1 := deref_mut_back s1
  ok { self with items := v1, closing := v }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::cut]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.cut
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result coordinator.Coordinator
  := do
  let s := alloc.vec.Vec.deref self.items
  let s1 := alloc.vec.Vec.deref live.of.names
  let v ← coordinator.gone s s1 self.dropped
  coordinator.Coordinator.close { self with dropped := v } live

/-- [serac::coordinator::{serac::coordinator::Coordinator}::close_flights]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.close_flights
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let self1 ← coordinator.Coordinator.retell self
  let (o, o1) := core.option.Option.take self1.current
  let self2 ←
    match o with
    | none => ok { self1 with current := o1 }
    | some live =>
      coordinator.Coordinator.cut { self1 with current := o1 } live
  let (o2, o3) := core.option.Option.take self2.ahead
  match o2 with
  | none => ok { self2 with ahead := o3, waits := false }
  | some live =>
    let self3 ← coordinator.Coordinator.close { self2 with ahead := o3 } live
    ok { self3 with waits := false }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::used]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.used
  (self : coordinator.Coordinator) :
  Result (Option (Array Std.U8 64#usize))
  := do
  match self.current with
  | none => ok none
  | some live => ok (some live.pool)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::tidy]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.tidy
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let used ← coordinator.Coordinator.used self
  let first ← coordinator.Coordinator.first self
  let s := alloc.vec.Vec.deref self.pools
  let (i, v, v1) ← coordinator.drop_stranded self.items s self.dropped
  let (i1, i2) := self.counts.lost
  let i3 ← i1 + i
  let s1 := alloc.vec.Vec.deref v
  let (i4, v2, v3) ← coordinator.drop_idle self.pools s1 used first v1
  let i5 ← i2 + i4
  ok
    {
      self
        with
        items := v,
        pools := v2,
        dropped := v3,
        counts := { self.counts with lost := (i3, i5) }
    }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::lacks]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.lacks
  (self : coordinator.Coordinator) (attempts1 : Std.Usize)
  (nonces1 : Std.Usize) :
  Result (coordinator.Want × coordinator.Coordinator)
  := do
  let b := core.option.Option.is_none self.message
  let self1 ← if b
              then coordinator.Coordinator.close_flights self
              else ok self
  let self2 ← coordinator.Coordinator.tidy self1
  let s := alloc.vec.Vec.deref self2.items
  let free ← coordinator.free_nonces s
  let s1 := alloc.vec.Vec.deref self2.pools
  let s2 := alloc.vec.Vec.deref self2.items
  let room ← coordinator.room s1 s2 nonces1
  if free >= attempts1
  then ok (coordinator.Want.Attempts, self2)
  else
    let b1 ← coordinator.Coordinator.first self2
    if b1
    then
      if room
      then ok (coordinator.Want.Nonces, self2)
      else ok (coordinator.Want.Kits, self2)
    else ok (coordinator.Want.Nonces, self2)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::ask]: loop body 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.serac.coordinator.Coordinator.ask_loop.body
  (i : Std.U32) (dropped : alloc.vec.Vec Std.U8) (both : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i1 ← i >>> j
    let i2 ← lift (i1 &&& 1#u32)
    if i2 = 1#u32
    then
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 dropped
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))
    else
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 both
      let out1 ← alloc.vec.Vec.push out v
      ok (cont (iter1, out1))

/-- [serac::coordinator::{serac::coordinator::Coordinator}::ask]: loop 0:
    Source: 'serac/src/coordinator.rs' -/
@[rust_loop]
def _root_.serac.coordinator.Coordinator.ask_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (dropped : alloc.vec.Vec Std.U8) (both : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.ask_loop.body i dropped both
      iter1 out1)
    (iter, out)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::ask]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.ask
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.deref self.dropped
  let i ← party.MOST_DROPPED / 2#usize
  let dropped ← coordinator.listed s i
  let s1 := alloc.vec.Vec.deref self.spent
  let i1 ← party.MOST_DROPPED / 2#usize
  let both ← coordinator.listed s1 i1
  let i2 := alloc.vec.Vec.len both
  let i3 ← i2 / 10#usize
  let i4 := alloc.vec.Vec.len dropped
  let i5 ← i4 / 10#usize
  let s2 := alloc.vec.Vec.deref dropped
  let both1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 both s2
  let out ←
    coordinator.Coordinator.ask_loop
      { start := 0#usize, «end» := self.terms.n } self.signers dropped both1
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  ok (out, { self with asked := (i3, i5) })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::plan_attempts]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.plan_attempts
  (self : coordinator.Coordinator) (count : Std.Usize) (all : Std.U32) :
  Result ((core.result.Result (order.Task × (Option attempts.Layout) ×
    seed_engine.program.Plan) seed_engine.Abort) × coordinator.Coordinator)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.items)
  let i ← 1#usize + self.group.profile.cores.stages
  let (columns, s1) ← coordinator.carried s i count
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      order.Name)) columns 0#usize
  let i1 := alloc.vec.Vec.len v
  if i1 < count
  then
    let v1 := deref_mut_back s1
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s3 ← coordinator.set s2 pool.State.Locked pool.State.Free
    let v2 := deref_mut_back1 s3
    ok (core.result.Result.Err seed_engine.Abort.Used,
      { self with items := v2 })
  else
    let s2 := alloc.vec.Vec.deref columns
    let names ← coordinator.rows s2 count
    let s3 := alloc.vec.Vec.deref names
    let r ←
      attempts.Layout.impl.new self.group.profile self.terms (self.signers,
        all, self.turn) s3
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (layout, plan) := val
      let i2 ← profile.Profile.dealing self.group.profile
      let i3 ← self.turn + i2
      let i4 ← i3 % self.group.profile.t
      let v1 := deref_mut_back s1
      ok (core.result.Result.Ok (order.Task.Attempts self.turn names, some
        layout, plan), { self with turn := i4, items := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (order.Task × (Option attempts.Layout) × seed_engine.program.Plan)
          (core.convert.FromSame seed_engine.Abort) residual
      let v1 := deref_mut_back s1
      ok (r1, { self with items := v1 })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::plan_nonces]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.plan_nonces
  (self : coordinator.Coordinator) (count : Std.Usize) (all : Std.U32) :
  Result (core.result.Result (order.Task × (Option attempts.Layout) ×
    seed_engine.program.Plan) seed_engine.Abort)
  := do
  let s := alloc.vec.Vec.deref self.pools
  let b ← coordinator.Coordinator.first self
  let r ← coordinator.newest s b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← nonces.Layout.new self.limits self.terms self.signers all count
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (_, plan) := val1
      ok (core.result.Result.Ok (order.Task.Nonces count val, none, plan))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (order.Task × (Option attempts.Layout) × seed_engine.program.Plan)
        (core.convert.FromSame seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (order.Task × (Option attempts.Layout) × seed_engine.program.Plan)
      (core.convert.FromSame seed_engine.Abort) residual

/-- [serac::coordinator::{serac::coordinator::Coordinator}::plan]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.plan
  (self : coordinator.Coordinator) (want : coordinator.Want)
  (count : Std.Usize) (all : Std.U32) :
  Result ((core.result.Result (order.Task × (Option attempts.Layout) ×
    seed_engine.program.Plan) seed_engine.Abort) × coordinator.Coordinator)
  := do
  match want with
  | coordinator.Want.Attempts =>
    coordinator.Coordinator.plan_attempts self count all
  | coordinator.Want.Nonces =>
    let r ← coordinator.Coordinator.plan_nonces self count all
    ok (r, self)
  | coordinator.Want.Kits =>
    let r ← kits.plan self.group.profile self.terms self.signers all count
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (order.Task.Kits count, none, val), self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (order.Task × (Option attempts.Layout) × seed_engine.program.Plan)
          (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, self)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::full]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.full
  (self : coordinator.Coordinator) (want : coordinator.Want)
  (count : Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.spent
  let i1 := alloc.vec.Vec.len self.dropped
  let i2 ← i + i1
  let s := alloc.vec.Vec.deref self.dropped
  let i3 ← coordinator.wholes s
  let i4 ← kits.MOST * i3
  let lists ← i2 + i4
  let i5 := alloc.vec.Vec.len self.ready
  let i6 := alloc.vec.Vec.len self.closing
  let i7 ← i5 + i6
  let i8 := alloc.vec.Vec.len self.told
  let i9 ← i7 + i8
  let attempts1 ← i9 + 2#usize
  let i10 := alloc.vec.Vec.len self.pools
  let s1 := alloc.vec.Vec.deref self.pools
  let i11 ← coordinator.kits_left s1
  let kits1 ← i10 + i11
  let i12 := alloc.vec.Vec.len self.items
  let i13 ← i12 + lists
  let i14 ← i13 + attempts1
  let i15 ← i14 + kits1
  let i16 ← lift (UScalar.cast_fromBool .Usize self.waits)
  let i17 ← 2#usize * i16
  let held ← i15 + i17
  let b ←
    coordinator.Want.Insts.CoreCmpPartialEqWant.eq want
      coordinator.Want.Attempts
  let each ←
    if b
    then 1#usize + self.group.profile.cores.stages
    else ok 1#usize
  if count > party.MOST_HELD
  then ok true
  else
    let i18 ← each * count
    let i19 ← held + i18
    let b1 ←
      coordinator.Want.Insts.CoreCmpPartialEqWant.eq want coordinator.Want.Kits
    let i20 ← lift (UScalar.cast_fromBool .Usize b1)
    let i21 ← i19 + i20
    ok (i21 > party.MOST_HELD)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::request]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.request
  (self : coordinator.Coordinator) (want : coordinator.Want)
  (count : Std.Usize) (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let b := core.option.Option.is_some self.work
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    let b1 ← coordinator.counts want count
    if b1
    then
      let b2 ← coordinator.sized salts self.terms.n 64#usize
      if b2
      then
        let (i, i1) := self.asked
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            order.Name) self.spent { start := i }
        let v ← alloc.slice.Slice.to_vec order.Name.Insts.CoreCloneClone s
        let s1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            order.Name) self.dropped { start := i1 }
        let v1 ← alloc.slice.Slice.to_vec order.Name.Insts.CoreCloneClone s1
        let b3 ←
          coordinator.Coordinator.full
            { self with spent := v, dropped := v1, asked := (0#usize, 0#usize)
            } want count
        if b3
        then
          ok (core.result.Result.Err seed_engine.Abort.Order,
            { self with spent := v, dropped := v1, asked := (0#usize, 0#usize)
            })
        else
          let i2 ← 1#u32 <<< self.terms.n
          let all ← i2 - 1#u32
          let (r, self1) ←
            coordinator.Coordinator.plan
              {
                self
                  with
                  spent := v, dropped := v1, asked := (0#usize, 0#usize)
              } want count all
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let (task, layout, plan) := val
            let body ← order.Order.encode { signers := self1.signers, task }
            let salts1 ← coordinator.digests salts
            let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let a ←
              seed_engine.name.Request.name
                {
                  kid := self1.group.kid,
                  setup := self1.group.setup,
                  preparers := all,
                  outsiders := 0#u32,
                  body,
                  salts := salts1
                } s2
            let r1 ← seed_engine.relay.Relay.new plan a
            let v2 ←
              seed_engine.name.Request.encode
                {
                  kid := self1.group.kid,
                  setup := self1.group.setup,
                  preparers := all,
                  outsiders := 0#u32,
                  body,
                  salts := salts1
                }
            ok (core.result.Result.Ok v2,
              {
                self1
                  with
                  work :=
                    (some
                      {
                        relay := r1,
                        layout,
                        order := { signers := self1.signers, task }
                      })
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r1, self1)
      else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::fail]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.work
  let (g, v, o2) ←
    match o with
    | none => ok (self.group, self.dropped, o1)
    | some work =>
      do
      let b ← seed_engine.relay.Relay.ended work.relay
      let (g1, v1) ←
        if b
        then
          do
          let count ←
            coordinator.made work.order.task self.group.profile.cores.stages
          let a ← seed_engine.relay.Relay.digest work.relay
          let v2 ← coordinator.list_made self.dropped a count
          ok (self.group, v2)
        else ok (self.group, self.dropped)
      ok (g1, v1, o1)
  let (v1, v2) ← coordinator.remove_locked self.items v
  ok { self with group := g, items := v1, dropped := v2, work := o2 }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::knows]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.knows
  (self : coordinator.Coordinator) (batch : Array Std.U8 64#usize) :
  Result Bool
  := do
  let b ← coordinator.flies_in self.current batch
  let b1 ← coordinator.flies_in self.ahead batch
  let s := alloc.vec.Vec.deref self.items
  let b2 ← coordinator.made_in s batch
  let s1 := alloc.vec.Vec.deref self.pools
  let o ← coordinator.pool_of s1 batch
  let b3 := core.option.Option.is_some o
  let s2 := alloc.vec.Vec.deref self.ready
  let b4 ← coordinator.ready_in s2 batch
  ok (((b2 || b3) || b4) || (b || b1))

/-- [serac::coordinator::{serac::coordinator::Coordinator}::batch]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.batch
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some work =>
    let (r, r1) ← seed_engine.relay.Relay.round work.relay messages
    match r with
    | core.result.Result.Ok replies =>
      let ended ← seed_engine.relay.Relay.ended r1
      let batch ← seed_engine.relay.Relay.digest r1
      let b ←
        coordinator.Coordinator.knows
          { self with work := (some { work with relay := r1 }) } batch
      if ended && b
      then
        let self1 ← coordinator.Coordinator.fail { self with work := none }
        ok (core.result.Result.Err seed_engine.Abort.Used, self1)
      else
        ok (core.result.Result.Ok (replies, ended),
          { self with work := (some { work with relay := r1 }) })
    | core.result.Result.Err why =>
      let self1 ←
        coordinator.Coordinator.fail
          { self with work := (some { work with relay := r1 }) }
      ok (core.result.Result.Err why, self1)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::deposits]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.deposits
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec deposits.Both) seed_engine.Abort)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order)
  | some work =>
    let b ← seed_engine.relay.Relay.ended work.relay
    if b
    then
      let i := Slice.len answers
      if i != self.terms.n
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i1 ← lift (~~~ self.signers)
        let v ← seed_engine.program.members i1
        let s := alloc.vec.Vec.deref v
        let i2 ← self.terms.n - self.group.profile.t
        let sent ← coordinator.answers_of answers s i2
        match work.order.task with
        | order.Task.Attempts _ _ =>
          ok (core.result.Result.Ok (alloc.vec.Vec.new deposits.Both))
        | order.Task.Nonces count o =>
          match o with
          | none =>
            ok (core.result.Result.Ok (alloc.vec.Vec.new deposits.Both))
          | some _ =>
            let s1 := alloc.vec.Vec.deref sent
            deposits.nonce_sums count s1
        | order.Task.Kits count =>
          let b1 ← coordinator.Coordinator.first self
          if b1
          then
            let s1 := alloc.vec.Vec.deref sent
            deposits.pool_sums self.group.profile.t count s1
          else ok (core.result.Result.Ok (alloc.vec.Vec.new deposits.Both))
    else ok (core.result.Result.Err seed_engine.Abort.Order)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::bind]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.bind
  (self : coordinator.Coordinator) (batch : Array Std.U8 64#usize)
  (order1 : Slice (alloc.vec.Vec (Option order.Name)))
  (seen : alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32))) :
  Result coordinator.Coordinator
  := do
  let (s, _) ← lift (alloc.vec.Vec.deref_mut seen)
  let (new, v, v1, _) ←
    coordinator.hold_all self.items self.spent batch order1 s
  let i := Slice.len order1
  let i1 := alloc.vec.Vec.len new
  let i2 ← i - i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← self.counts.void + i3
  let (old, v2) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault coordinator.Ready)
      self.ready
  let (_, v3) ← coordinator.pour new v2
  let (v4, _) ← alloc.vec.Vec.append Global v3 old
  ok
    {
      self
        with
        items := v,
        spent := v1,
        ready := v4,
        counts := { self.counts with void := i4 }
    }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::pass]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.pass
  (self : coordinator.Coordinator) (sums : alloc.vec.Vec deposits.Both) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some work =>
    let batch ← seed_engine.relay.Relay.digest work.relay
    match work.order.task with
    | order.Task.Attempts _ names =>
      match work.layout with
      | none => ok (core.result.Result.Ok (), { self with work := o1 })
      | some layout =>
        let s := alloc.vec.Vec.deref names
        let v ← attempts.seen self.group.profile layout work.relay
        let self1 ←
          coordinator.Coordinator.bind { self with work := o1 } batch s v
        ok (core.result.Result.Ok (), self1)
    | order.Task.Nonces count pool1 =>
      let (v, _) ← coordinator.hold_nonces self.items batch count pool1 sums
      ok (core.result.Result.Ok (), { self with items := v, work := o1 })
    | order.Task.Kits count =>
      let (k, _) ← coordinator.new_pool batch count sums
      let v ← alloc.vec.Vec.push self.pools k
      ok (core.result.Result.Ok (), { self with pools := v, work := o1 })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::passed]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.passed
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let r ← coordinator.Coordinator.deposits self answers
  match r with
  | core.result.Result.Ok sums => coordinator.Coordinator.pass self sums
  | core.result.Result.Err why =>
    let self1 ← coordinator.Coordinator.fail self
    ok (core.result.Result.Err why, self1)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::discard]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.discard
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  ok
    {
      self
        with
        items := (alloc.vec.Vec.new coordinator.Known),
        pools := (alloc.vec.Vec.new coordinator.Kits),
        spent := (alloc.vec.Vec.new order.Name),
        dropped := (alloc.vec.Vec.new order.Name),
        asked := (0#usize, 0#usize),
        ready := (alloc.vec.Vec.new coordinator.Ready),
        work := none,
        message := none,
        current := none,
        ahead := none,
        waits := false,
        closing := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
        told := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
        named := none
    }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::start]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.start
  (self : coordinator.Coordinator)
  (message : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result ((Option coordinator.Live) × coordinator.Coordinator × (Slice
    (alloc.vec.Vec Std.U8)))
  := do
  let (o, v) ← alloc.vec.Vec.pop Global self.ready
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out1 ← coordinator.heads out party.START val.batch val.k
    let i ← self.counts.started + 1#u64
    let s := alloc.vec.Vec.deref val.difference
    let (a, a1) := message
    let view1 ← view.View.new self.limits s a1 self.signers
    let d ← sign.first self.limits val.batch val.k a
    let kit ← deposits.Both.Insts.CoreDefaultDefault.default
    let nonce ← deposits.Both.Insts.CoreDefaultDefault.default
    let a2 := Array.repeat 64#usize 0#u8
    ok (some
      {
        of := val,
        view := view1,
        d,
        sent := 0#usize,
        common := (alloc.vec.Vec.new Std.U8),
        «private» := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
        pool := a2,
        kit,
        nonce
      }, { self with ready := v, counts := { self.counts with started := i } },
      out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        coordinator.Live residual
    ok (o1, { self with ready := v }, out)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::look]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.look
  (self : coordinator.Coordinator)
  (message : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Coordinator × (Slice (alloc.vec.Vec Std.U8)))
  := do
  if self.look_ahead
  then
    let b := core.option.Option.is_none self.ahead
    if b
    then
      let (o, self1, out1) ← coordinator.Coordinator.start self message out
      let b1 := core.option.Option.is_some o
      ok ({ self1 with ahead := o, ahead_due := b1 }, out1)
    else ok (self, out)
  else ok (self, out)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::name_kit]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.name_kit
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (out : Slice (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Coordinator × coordinator.Live × (Slice (alloc.vec.Vec
    Std.U8)))
  := do
  let s := alloc.vec.Vec.deref self.items
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.pools)
  let (o, s2) ← coordinator.draw_kit s s1 live
  match o with
  | none => let v := deref_mut_back s2
            ok ({ self with pools := v }, live, out)
  | some p =>
    let («name», sums) := p
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ «name» ]))
    let v ← coordinator.listed s3 1#usize
    let s4 := alloc.vec.Vec.deref v
    let out1 ← coordinator.append out s4
    let a ← sign.named self.limits live.d «name»
    let i ← self.counts.kits + 1#u64
    let v1 := deref_mut_back s2
    ok
      ({
         self
           with
           pools := v1,
           named := (some «name»),
           counts := { self.counts with kits := i }
       }, { live with d := a, pool := «name».batch, kit := sums }, out1)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::closed]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.closed
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let out ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) self.group.profile.t
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (s1, v, told) ←
    coordinator.closes s self.closing (alloc.vec.Vec.new ((Array Std.U8
      64#usize) × Std.Usize))
  let out1 := deref_mut_back s1
  ok (out1,
    { self with ahead_due := false, waits := true, closing := v, told })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::advance]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.advance
  (self : coordinator.Coordinator)
  (message : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize)))
  (live : coordinator.Live) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let (out, self1) ← coordinator.Coordinator.closed self
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s1 ← coordinator.replies s live
  let v ← alloc.vec.Vec.clear Global live.private
  let i ← live.sent + 1#usize
  let (self2, live1, out1) ←
    if i = self.group.profile.cores.stages
    then
      do
      let out2 := deref_mut_back s1
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out2)
      let (self3, l, s3) ←
        coordinator.Coordinator.name_kit self1
          { live with sent := i, «private» := v } s2
      let out3 := deref_mut_back1 s3
      ok (self3, l, out3)
    else
      let out2 := deref_mut_back s1
      ok (self1, { live with sent := i, «private» := v }, out2)
  let i1 ← self.group.profile.cores.stages + 1#usize
  let (self3, live2) ←
    if live1.sent <= i1
    then
      do
      let i2 ← rule.SPEND
      let b ← view.Limits.holds self2.limits i2
      let (v1, v2, l) ←
        if b
        then
          coordinator.spend self2.items self2.spent live1
            self.group.profile.cores.stages
        else ok (self2.items, self2.spent, live1)
      ok ({ self2 with items := v1, spent := v2 }, l)
    else ok (self2, live1)
  if live2.sent <= self.group.profile.cores.stages
  then
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut out1)
    let (self4, s3) ← coordinator.Coordinator.look self3 message s2
    let out2 := deref_mut_back1 s3
    ok (out2, { self4 with current := (some live2) })
  else ok (out1, { self3 with current := (some live2) })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::open]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.open
  (self : coordinator.Coordinator)
  (message : ((Array Std.U8 64#usize) × (Array Std.U8 64#usize))) :
  Result (coordinator.Turn × coordinator.Coordinator)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.ready
  if b
  then
    let i := alloc.vec.Vec.len self.closing
    if i < coordinator.PILE
    then ok (coordinator.Turn.Empty coordinator.Want.Attempts, self)
    else
      let (v, self1) ← coordinator.Coordinator.closed self
      ok (coordinator.Turn.Send v, self1)
  else
    let (out, self1) ← coordinator.Coordinator.closed self
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let (o, self2, s1) ← coordinator.Coordinator.start self1 message s
    let i ← self2.counts.tried + 1#u64
    let out1 := deref_mut_back s1
    ok (coordinator.Turn.Send out1,
      { self2 with current := o, counts := { self2.counts with tried := i } })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::settle]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.settle
  (self : coordinator.Coordinator) :
  Result (Bool × coordinator.Coordinator)
  := do
  let b := core.option.Option.is_none self.current
  let (o, o1, c) ←
    if b
    then
      let b1 := core.option.Option.is_some self.ahead
      if b1
      then
        do
        let (o2, o3) := core.option.Option.take self.ahead
        let i ← self.counts.tried + 1#u64
        ok (o2, o3, { self.counts with tried := i })
      else ok (self.current, self.ahead, self.counts)
    else ok (self.current, self.ahead, self.counts)
  let (o2, o3) := core.option.Option.take o
  match o2 with
  | none => ok (false, { self with current := o3, ahead := o1, counts := c })
  | some live =>
    let i ← live.sent + 1#usize
    let lacks : Bool ←
      if i = self.group.profile.cores.stages
      then
        do
        let s := alloc.vec.Vec.deref self.items
        let s1 := alloc.vec.Vec.deref self.pools
        let o4 ← coordinator.source s s1 live
        ok (core.option.Option.is_none o4)
      else ok false
    if lacks
    then
      let b1 ←
        coordinator.Coordinator.first
          { self with current := o3, ahead := o1, counts := c }
      if b1
      then
        let self1 ←
          coordinator.Coordinator.close
            { self with current := o3, ahead := o1, counts := c } live
        ok (false, self1)
      else ok (true, { self with current := o2, ahead := o1, counts := c })
    else ok (false, { self with current := o2, ahead := o1, counts := c })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::go_on]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.go_on
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  match self.message with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some message =>
    let (b, self1) ←
      coordinator.Coordinator.settle
        {
          self
            with
            told := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
            named := none
        }
    if b
    then
      ok (core.result.Result.Ok (coordinator.Turn.Empty coordinator.Want.Kits),
        self1)
    else
      let (b1, self2) ← coordinator.Coordinator.settle self1
      if b1
      then
        ok (core.result.Result.Ok (coordinator.Turn.Empty
          coordinator.Want.Kits), self2)
      else
        let (o, o1) := core.option.Option.take self2.current
        match o with
        | none =>
          let (t, self3) ←
            coordinator.Coordinator.open { self2 with current := o1 } message
          ok (core.result.Result.Ok t, self3)
        | some live =>
          let (v, self3) ←
            coordinator.Coordinator.advance { self2 with current := o1 }
              message live
          ok (core.result.Result.Ok (coordinator.Turn.Send v), self3)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::begin]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (ctx : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ← party.digests self.group ctx message
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | some _ =>
    let self1 ← coordinator.Coordinator.close_flights self
    coordinator.Coordinator.go_on { self1 with message := o }

/-- [serac::coordinator::{serac::coordinator::Coordinator}::resume]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.resume
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let self1 ←
    if self.waits
    then coordinator.Coordinator.close_flights self
    else ok self
  coordinator.Coordinator.go_on self1

/-- [serac::coordinator::{serac::coordinator::Coordinator}::common]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.common
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort)
  := do
  let signers ← seed_engine.program.members self.signers
  if live.sent = 0#usize
  then
    let s := alloc.vec.Vec.deref live.view.parts
    let s1 := alloc.vec.Vec.deref signers
    let v ← coordinator.tops self.limits s s1 answers
    ok (core.result.Result.Ok v)
  else
    let s := alloc.vec.Vec.deref live.view.parts
    let s1 := alloc.vec.Vec.deref signers
    let i ← nunatak_cores.profile.Profile.block self.group.profile.cores
    let r ← coordinator.blocks s s1 answers i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if live.sent = self.group.profile.cores.stages
      then
        let s2 := alloc.vec.Vec.deref live.view.parts
        let s3 := alloc.vec.Vec.deref signers
        let r1 ← coordinator.masked s2 s3 answers
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s4 ← lift (Array.to_slice (Array.make 1#usize [ val1 ]))
          let val2 ← seed_engine.wire.put_wide val s4 49#usize
          ok (core.result.Result.Ok val2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
            residual
      else ok (core.result.Result.Ok val)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual

/-- [serac::coordinator::{serac::coordinator::Coordinator}::show]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.show
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (common : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Bool seed_engine.Abort) × coordinator.Live)
  := do
  let s := alloc.vec.Vec.deref common
  let a ← sign.next self.limits live.d s
  let s1 := alloc.vec.Vec.deref common
  let (r, v) ← view.View.take live.view self.limits live.sent s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      ok (core.result.Result.Ok true, { live with view := v, d := a, common })
    else
      let i ← rule.CLOSE
      let b ← view.Limits.holds self.limits i
      ok (core.result.Result.Ok (¬ b), { live with view := v, d := a, common })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, { live with view := v, d := a, common })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::add]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.add
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result Bool seed_engine.Abort) × coordinator.Live)
  := do
  let plain ← sealed.open self.limits (self.signers, live.d) live.sent answers
  let answers1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
      (alloc.vec.Vec Std.U8)) plain ()
  let r ← coordinator.Coordinator.common self live answers1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if live.sent = self.group.profile.cores.stages
    then
      let b ← coordinator.Coordinator.first self
      if b
      then
        let s := alloc.vec.Vec.deref live.view.parts
        let v ← seed_engine.program.members self.signers
        let s1 := alloc.vec.Vec.deref v
        let r1 ← coordinator.tags s s1 answers1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          coordinator.Coordinator.show self { live with «private» := val1 } val
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Bool (core.convert.FromSame seed_engine.Abort) residual
          ok (r2, live)
      else coordinator.Coordinator.show self live val
    else coordinator.Coordinator.show self live val
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Bool (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, live)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::finish]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.finish
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (z : Slice Std.U32) :
  Result ((Option (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let a := Array.repeat 256#usize 0#u32
  let polys := Array.repeat 5#usize a
  let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut polys)
  let (s1, as_flattened_mut_back) ← core.slice.SliceArray.as_flattened_mut s
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 z
  let s3 := as_flattened_mut_back s2
  let polys1 := to_slice_mut_back s3
  let s4 ← lift (Array.to_slice polys1)
  let i1 ← mldsa.ring.vector_norm s4 5#usize
  let i2 ← 1#u32 <<< 21#i32
  let i3 ← lift (UScalar.cast_fromBool .U64 (i1 < i2))
  let i4 ← self.counts.passed + i3
  let s5 ← lift (Array.to_slice live.view.c_tilde)
  let s6 ← lift (Array.to_slice polys1)
  let s7 ← lift (Array.to_slice live.view.w1)
  let (s8, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (made, s9) ←
    mldsa.verify.PublicKey.assemble_for self.key live.view.c s5 s6 s7 s8
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch self.message
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, mu) := val
    if made
    then
      let sig1 := deref_mut_back s9
      let s10 := alloc.vec.Vec.deref sig1
      let b ← mldsa.verify.PublicKey.verify_mu self.key mu s10
      if b
      then
        ok (some sig1,
          { self with counts := { self.counts with passed := i4 } })
      else ok (none, { self with counts := { self.counts with passed := i4 } })
    else ok (none, { self with counts := { self.counts with passed := i4 } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (alloc.vec.Vec Std.U8) residual
    ok (o, { self with counts := { self.counts with passed := i4 } })

/-- [serac::coordinator::{serac::coordinator::Coordinator}::heard]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.heard
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  if self.waits
  then
    let b ← coordinator.sized answers self.group.profile.t 0#usize
    if b
    then coordinator.Coordinator.go_on { self with waits := false }
    else
      let self1 ← coordinator.Coordinator.close_flights self
      ok (core.result.Result.Err seed_engine.Abort.Malformed, self1)
  else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::release]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.release
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (own : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Bool × (Option (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Coordinator × coordinator.Live)
  := do
  let b ←
    profile.Kind.Insts.CoreCmpPartialEqKind.eq self.group.profile.kind
      profile.Kind.Second
  if b
  then
    let r ← release.open self.limits live.d self.signers own
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s := alloc.vec.Vec.deref val
      let (o, self1) ← coordinator.Coordinator.finish self live s
      ok (core.result.Result.Ok (false, o), self1, live)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Bool × (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, self, live)
  else
    let i ← self.group.profile.cores.stages + 1#usize
    if live.sent > i
    then
      let s := alloc.vec.Vec.deref live.common
      let r ← answer.answered self.limits live.d s self.signers live.kit own
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val
        let (o, self1) ← coordinator.Coordinator.finish self live s1
        ok (core.result.Result.Ok (false, o), self1, live)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r1, self, live)
    else
      let s := alloc.vec.Vec.deref self.pools
      let o ← coordinator.pool_of s live.pool
      match o with
      | none => ok (core.result.Result.Err seed_engine.Abort.Used, self, live)
      | some «at» =>
        let t ← answer.Statistic.new self.limits live.view.c
        let k ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            coordinator.Kits) self.pools «at»
        let r ← answer.opened t live.view.d k.sums live.kit live.nonce own
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (true, none), self,
            { live with common := val })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Bool × (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
              seed_engine.Abort) residual
          ok (r1, self, live)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::take_ahead]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.take_ahead
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result coordinator.Coordinator
  := do
  if self.ahead_due
  then
    let (o, o1) := core.option.Option.take self.ahead
    match o with
    | none => ok { self with ahead := o1 }
    | some ahead =>
      let (r, ahead1) ←
        coordinator.Coordinator.add { self with ahead := o1 } ahead answers
      match r with
      | core.result.Result.Ok b =>
        if b
        then ok { self with ahead := (some ahead1) }
        else
          let i ← self.counts.tried + 1#u64
          coordinator.Coordinator.close
            { self with ahead := o1, counts := { self.counts with tried := i }
            } ahead1
      | core.result.Result.Err _ =>
        let i ← self.counts.tried + 1#u64
        coordinator.Coordinator.close
          { self with ahead := o1, counts := { self.counts with tried := i } }
          ahead1
  else ok self

/-- [serac::coordinator::{serac::coordinator::Coordinator}::take]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.take
  (self : coordinator.Coordinator) (live : coordinator.Live)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Bool × (Option (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Coordinator × coordinator.Live)
  := do
  let v ← seed_engine.program.members self.signers
  let s := alloc.vec.Vec.deref v
  let lengths ← coordinator.lengths self.limits live self.ahead_due s
  let s1 := alloc.vec.Vec.deref lengths
  let b ← coordinator.fit answers s1
  if b
  then
    let s2 := alloc.vec.Vec.deref lengths
    let (own, more) ← coordinator.cut answers s2
    if live.sent > self.group.profile.cores.stages
    then
      let i ← self.group.profile.cores.stages + 1#usize
      let i1 ← lift (UScalar.cast_fromBool .U64 (live.sent = i))
      let i2 ← self.counts.nonces + i1
      let s3 := alloc.vec.Vec.deref own
      coordinator.Coordinator.release
        { self with counts := { self.counts with nonces := i2 } } live s3
    else
      let i ← lift (UScalar.cast_fromBool .U64 (live.sent > 0#usize))
      let i1 ← self.counts.stages + i
      let s3 := alloc.vec.Vec.deref own
      let (r, live1) ←
        coordinator.Coordinator.add
          { self with counts := { self.counts with stages := i1 } } live s3
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s4 := alloc.vec.Vec.deref more
        let self1 ←
          coordinator.Coordinator.take_ahead
            { self with counts := { self.counts with stages := i1 } } s4
        ok (core.result.Result.Ok (val, none), self1, live1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × (Option (alloc.vec.Vec Std.U8))) (core.convert.FromSame
            seed_engine.Abort) residual
        ok (r1, { self with counts := { self.counts with stages := i1 } },
          live1)
  else ok (core.result.Result.Err seed_engine.Abort.Malformed, self, live)

/-- [serac::coordinator::{serac::coordinator::Coordinator}::refuse]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.refuse
  (self : coordinator.Coordinator) (live : coordinator.Live) :
  Result coordinator.Coordinator
  := do
  let self1 ← coordinator.Coordinator.retell self
  let self2 ← coordinator.Coordinator.cut self1 live
  let (o, o1) := core.option.Option.take self2.ahead
  match o with
  | none => ok { self2 with ahead := o1 }
  | some ahead =>
    coordinator.Coordinator.close { self2 with ahead := o1 } ahead

/-- [serac::coordinator::{serac::coordinator::Coordinator}::round]:
    Source: 'serac/src/coordinator.rs' -/
def _root_.serac.coordinator.Coordinator.round
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.current
  match o with
  | none => coordinator.Coordinator.heard { self with current := o1 } answers
  | some live =>
    let (r, self1, live1) ←
      coordinator.Coordinator.take { self with current := o1, waits := false }
        live answers
    match r with
    | core.result.Result.Ok p =>
      let (b, o2) := p
      match o2 with
      | none =>
        if b
        then
          coordinator.Coordinator.go_on { self1 with current := (some live1) }
        else
          let self2 ← coordinator.Coordinator.close self1 live1
          coordinator.Coordinator.go_on self2
      | some sig =>
        let self2 ← coordinator.Coordinator.close self1 live1
        ok (core.result.Result.Ok (coordinator.Turn.Signed sig),
          {
            self2
              with
              message := none,
              told := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × Std.Usize)),
              named := none
          })
    | core.result.Result.Err why =>
      let self2 ← coordinator.Coordinator.refuse self1 live1
      ok (core.result.Result.Err why, self2)

end serac
