-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
import Rust.ChainRelay.Funs.AllocSrcVecMod
import Rust.ChainRelay.Funs.BytesSrcBytes
import Rust.ChainRelay.Funs.CoreSrcOpsRange
import Rust.ChainRelay.Funs.CoreSrcSliceCmp
import Rust.ChainRelay.Funs.CoreSrcTime
import Rust.ChainRelay.Funs.Wire
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.Cow
import Rust.Std.Extra.IterMore
import Rust.Std.Extra.Keep
import Rust.Std.Extra.NonZero
import Rust.Std.Extra.NonZeroMore
import Rust.Std.Extra.Numbers
import Rust.Std.Extra.TimeMore
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

variable [X : Ext]

/-- [chain_relay::core::LIST]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.LIST : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 105#u8, 99#u8, 97#u8,
      116#u8, 101#u8, 45#u8, 114#u8, 101#u8, 108#u8, 97#u8, 121#u8, 47#u8,
      108#u8, 105#u8, 115#u8, 116#u8
      ])

/-- [chain_relay::core::PART]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.PART : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 105#u8, 99#u8, 97#u8,
      116#u8, 101#u8, 45#u8, 114#u8, 101#u8, 108#u8, 97#u8, 121#u8, 47#u8,
      112#u8, 97#u8, 114#u8, 116#u8
      ])

/-- [chain_relay::core::FINGERPRINT]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.FINGERPRINT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 29#usize [
      99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 105#u8, 99#u8, 97#u8,
      116#u8, 101#u8, 45#u8, 114#u8, 101#u8, 108#u8, 97#u8, 121#u8, 47#u8,
      102#u8, 105#u8, 110#u8, 103#u8, 101#u8, 114#u8, 112#u8, 114#u8, 105#u8,
      110#u8, 116#u8
      ])

/-- [chain_relay::core::DRAW]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.DRAW : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 105#u8, 99#u8, 97#u8,
      116#u8, 101#u8, 45#u8, 114#u8, 101#u8, 108#u8, 97#u8, 121#u8, 47#u8,
      100#u8, 114#u8, 97#u8, 119#u8
      ])

/-- [chain_relay::core::ORDER]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.ORDER : Slice Std.U8 :=
  Array.to_slice
    (Array.make 23#usize [
      99#u8, 101#u8, 114#u8, 116#u8, 105#u8, 102#u8, 105#u8, 99#u8, 97#u8,
      116#u8, 101#u8, 45#u8, 114#u8, 101#u8, 108#u8, 97#u8, 121#u8, 47#u8,
      111#u8, 114#u8, 100#u8, 101#u8, 114#u8
      ])

/-- [chain_relay::core::HELD]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.core.HELD : Std.Usize := 1024#usize

/-- [chain_relay::core::LONGEST]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.LONGEST : Result Std.Usize :=
  ok (UScalar.cast .Usize core.num.U32.MAX)

/-- [chain_relay::core::WHOLE]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.WHOLE : Result Std.Usize := 1#usize <<< 10#i32

/-- [chain_relay::core::SLACK]
    Source: 'relay/src/core.rs' -/
@[global_simps, irreducible]
def _root_.chain_relay.core.SLACK : Result core.time.Duration :=
  core.time.Duration.from_millis 2#u64

/-- [chain_relay::core::{impl core::clone::Clone for chain_relay::core::Settings}::clone]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Settings.Insts.CoreCloneClone.clone
  (self : core.Settings) : Result core.Settings := do
  ok self

/-- Trait implementation: [chain_relay::core::{impl core::clone::Clone for chain_relay::core::Settings}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Settings.Insts.CoreCloneClone : core.clone.Clone core.Settings := {
  clone := core.Settings.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::core::{impl core::marker::Copy for chain_relay::core::Settings}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Settings.Insts.CoreMarkerCopy : core.marker.Copy core.Settings := {
  cloneInst := core.Settings.Insts.CoreCloneClone
}

/-- [chain_relay::core::{impl core::clone::Clone for chain_relay::core::Action}::clone]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Action.Insts.CoreCloneClone.clone
  (self : core.Action) : Result core.Action := do
  match self with
  | core.Action.Broadcast __self_0 =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_0
    ok (core.Action.Broadcast b)
  | core.Action.Send __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    ok (core.Action.Send i b)
  | core.Action.Deliver __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    ok (core.Action.Deliver i b)
  | core.Action.Replay __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneU32.clone __self_0)
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    ok (core.Action.Replay i b)

/-- Trait implementation: [chain_relay::core::{impl core::clone::Clone for chain_relay::core::Action}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Action.Insts.CoreCloneClone : core.clone.Clone core.Action := {
  clone := core.Action.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::core::{impl core::marker::StructuralPartialEq for chain_relay::core::Action}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Action.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq core.Action := {
}

/-- [chain_relay::core::{impl core::cmp::PartialEq<chain_relay::core::Action> for chain_relay::core::Action}::eq]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Action.Insts.CoreCmpPartialEqAction.eq
  (self : core.Action) (other : core.Action) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | core.Action.Broadcast __self_0 =>
      match other with
      | core.Action.Broadcast __arg1_0 =>
        bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_0 __arg1_0
      | core.Action.Send _ _ => fail panic
      | core.Action.Deliver _ _ => fail panic
      | core.Action.Replay _ _ => fail panic
    | core.Action.Send __self_0 __self_1 =>
      match other with
      | core.Action.Broadcast _ => fail panic
      | core.Action.Send __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
        if b
        then bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
        else ok false
      | core.Action.Deliver _ _ => fail panic
      | core.Action.Replay _ _ => fail panic
    | core.Action.Deliver __self_0 __self_1 =>
      match other with
      | core.Action.Broadcast _ => fail panic
      | core.Action.Send _ _ => fail panic
      | core.Action.Deliver __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
        if b
        then bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
        else ok false
      | core.Action.Replay _ _ => fail panic
    | core.Action.Replay __self_0 __self_1 =>
      match other with
      | core.Action.Broadcast _ => fail panic
      | core.Action.Send _ _ => fail panic
      | core.Action.Deliver _ _ => fail panic
      | core.Action.Replay __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_0 __arg1_0)
        if b
        then bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
        else ok false
  else ok false

/-- Trait implementation: [chain_relay::core::{impl core::cmp::PartialEq<chain_relay::core::Action> for chain_relay::core::Action}]
    Source: 'relay/src/core.rs' -/
@[reducible]
impl_def core.Action.Insts.CoreCmpPartialEqAction : core.cmp.PartialEq
  core.Action core.Action := {
  eq := core.Action.Insts.CoreCmpPartialEqAction.eq
  ne := core.cmp.PartialEq.ne.trait_default
    core.Action.Insts.CoreCmpPartialEqAction
}

/-- [chain_relay::core::{impl core::cmp::Eq for chain_relay::core::Action}::assert_fields_are_eq]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Action.Insts.CoreCmpEq.assert_fields_are_eq
  (self : core.Action) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_relay::core::{impl core::cmp::Eq for chain_relay::core::Action}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Action.Insts.CoreCmpEq : core.cmp.Eq core.Action := {
  partialEqInst := core.Action.Insts.CoreCmpPartialEqAction
  assert_fields_are_eq := core.Action.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_relay::core::{impl core::clone::Clone for chain_relay::core::Counts}::clone]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Counts.Insts.CoreCloneClone.clone
  (self : core.Counts) : Result core.Counts := do
  ok self

/-- Trait implementation: [chain_relay::core::{impl core::clone::Clone for chain_relay::core::Counts}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Counts.Insts.CoreCloneClone : core.clone.Clone core.Counts := {
  clone := core.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::core::{impl core::marker::Copy for chain_relay::core::Counts}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Counts.Insts.CoreMarkerCopy : core.marker.Copy core.Counts := {
  cloneInst := core.Counts.Insts.CoreCloneClone
}

/-- [chain_relay::core::{impl core::default::Default for chain_relay::core::Counts}::default]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Counts.Insts.CoreDefaultDefault.default : Result core.Counts := do
  ok
    {
      announced := (core.default.DefaultU64.default),
      whole := (core.default.DefaultU64.default),
      asked := (core.default.DefaultU64.default),
      filled := (core.default.DefaultU64.default),
      filled_bytes := (core.default.DefaultU64.default),
      refused := (core.default.DefaultU64.default),
      rebuilt := (core.default.DefaultU64.default),
      pulled := (core.default.DefaultU64.default),
      replayed := (core.default.DefaultU64.default),
      malformed := (core.default.DefaultU64.default)
    }

/-- Trait implementation: [chain_relay::core::{impl core::default::Default for chain_relay::core::Counts}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Counts.Insts.CoreDefaultDefault : core.default.Default core.Counts
  := {
  default := core.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [chain_relay::core::{impl core::marker::StructuralPartialEq for chain_relay::core::Counts}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq core.Counts := {
}

/-- [chain_relay::core::{impl core::cmp::PartialEq<chain_relay::core::Counts> for chain_relay::core::Counts}::eq]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : core.Counts) (other : core.Counts) : Result Bool := do
  if self.announced = other.announced
  then
    if self.whole = other.whole
    then
      if self.asked = other.asked
      then
        if self.filled = other.filled
        then
          if self.filled_bytes = other.filled_bytes
          then
            if self.refused = other.refused
            then
              if self.rebuilt = other.rebuilt
              then
                if self.pulled = other.pulled
                then
                  if self.replayed = other.replayed
                  then ok (self.malformed = other.malformed)
                  else ok false
                else ok false
              else ok false
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [chain_relay::core::{impl core::cmp::PartialEq<chain_relay::core::Counts> for chain_relay::core::Counts}]
    Source: 'relay/src/core.rs' -/
@[reducible]
impl_def core.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  core.Counts core.Counts := {
  eq := core.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    core.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [chain_relay::core::{impl core::cmp::Eq for chain_relay::core::Counts}::assert_fields_are_eq]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : core.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_relay::core::{impl core::cmp::Eq for chain_relay::core::Counts}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Counts.Insts.CoreCmpEq : core.cmp.Eq core.Counts := {
  partialEqInst := core.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq := core.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_relay::core::{chain_relay::core::Kept}::length]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Kept.length (self : core.Kept) : Result Std.U64 := do
  let i ← bytes.bytes.Bytes.len self.message
  let i1 ← bytes.bytes.Bytes.len self.parts
  let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize i i1
  ok (UScalar.cast .U64 i2)

/-- [chain_relay::core::{chain_relay::core::Kept}::fill]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Kept.fill_loop.body
  (self : core.Kept) (missing : Slice Bool)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize missing i
    if b
    then
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref self.parts
      let i1 ← i * self.part
      let i2 ← i + 1#usize
      let i3 ← i2 * self.part
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
          { start := i1, «end» := i3 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [chain_relay::core::{chain_relay::core::Kept}::fill]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Kept.fill_loop
  (iter : core.ops.range.Range Std.Usize) (self : core.Kept)
  (missing : Slice Bool) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => core.Kept.fill_loop.body self missing iter1 out1)
    (iter, out)

/-- [chain_relay::core::{chain_relay::core::Kept}::fill]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Kept.fill
  (self : core.Kept) (missing : Slice Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← wire.write_bits (alloc.vec.Vec.new Std.U8) missing
  let i := Slice.len missing
  core.Kept.fill_loop { start := 0#usize, «end» := i } self missing out

/-- [chain_relay::core::{chain_relay::core::Offer}::live]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Offer.live
  (self : core.Offer) (now : core.time.Duration) (keep : core.time.Duration) :
  Result Bool
  := do
  match self.open with
  | none => ok self.fresh
  | some since =>
    if self.fresh
    then ok true
    else
      let d ← core.time.Duration.saturating_add since keep
      core.cmp.PartialOrd.lt.trait_default
        core.time.Duration.Insts.CoreCmpPartialOrdDuration now d

/-- [chain_relay::core::{chain_relay::core::Offer}::late]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Offer.late
  (self : core.Offer) (now : core.time.Duration) (timeout : core.time.Duration)
  :
  Result Bool
  := do
  match self.open with
  | none => ok self.running
  | some since =>
    if self.running
    then
      let d ← core.time.Duration.saturating_add since timeout
      core.cmp.PartialOrd.le.trait_default
        core.time.Duration.Insts.CoreCmpPartialOrdDuration d now
    else ok false

/-- [chain_relay::core::{chain_relay::core::Offer}::open_since]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Offer.open_since
  (self : core.Offer) (began : core.time.Duration) : Result Bool := do
  match self.open with
  | none => ok false
  | some since =>
    if self.running
    then
      core.cmp.PartialOrd.le.trait_default
        core.time.Duration.Insts.CoreCmpPartialOrdDuration began since
    else ok false

/-- [chain_relay::core::{chain_relay::core::Want}::new]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.new (slot : wire.Slot) : Result core.Want := do
  let d ← core.time.Duration.ZERO
  ok
    {
      slot,
      offers := (alloc.vec.Vec.new core.Offer),
      due := none,
      reach := 0#usize,
      asked := (alloc.vec.Vec.new Std.U32),
      began := d,
      parked := none,
      given := (alloc.vec.Vec.new (Std.U32 × core.time.Duration)),
      gave := (alloc.vec.Vec.new Std.U32)
    }

/-- [chain_relay::core::{chain_relay::core::Want}::announcers]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Want.announcers_loop.body
  (v : alloc.vec.Vec core.Offer) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer) v
        k
    let out1 ← alloc.vec.Vec.push out o1.peer
    ok (cont (iter1, out1))

/-- [chain_relay::core::{chain_relay::core::Want}::announcers]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Want.announcers_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Offer)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => core.Want.announcers_loop.body v iter1 out1)
    (iter, out)

/-- [chain_relay::core::{chain_relay::core::Want}::announcers]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.announcers
  (self : core.Want) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len self.offers
  core.Want.announcers_loop { start := 0#usize, «end» := i } self.offers
    (alloc.vec.Vec.new Std.U32)

/-- [chain_relay::core::{chain_relay::core::Want}::hear::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::hear::{closure}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.hear.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  (c : core.Want.hear.closure) (tupled_args : core.Offer) :
  Result (Bool × core.Want.hear.closure)
  := do
  ok (decide (tupled_args.peer = c), c)

/-- [chain_relay::core::{chain_relay::core::Want}::hear::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::hear::{closure}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.hear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  (c : core.Want.hear.closure) (o : core.Offer) : Result Bool := do
  let (b, _) ←
    core.Want.hear.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::hear::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::hear::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.hear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool :
  core.ops.function.FnOnce core.Want.hear.closure core.Offer Bool := {
  call_once :=
    core.Want.hear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::hear::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::hear::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.hear.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool :
  core.ops.function.FnMut core.Want.hear.closure core.Offer Bool := {
  FnOnceInst :=
    core.Want.hear.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
  call_mut :=
    core.Want.hear.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::Want}::hear]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.hear
  (self : core.Want) (offer : core.Offer) (due : core.time.Duration) :
  Result core.Want
  := do
  let s := alloc.vec.Vec.deref self.offers
  let i ← core.slice.Slice.iter s
  let (o, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      core.Want.hear.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool i
      offer.peer
  match o with
  | none =>
    let v ← alloc.vec.Vec.push self.offers offer
    let b := core.option.Option.is_none self.due
    if b
    then ok { self with offers := v, due := (some due) }
    else ok { self with offers := v }
  | some k =>
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        self.offers k
    let b ←
      core.cmp.PartialEq.ne.trait_default
        bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes o1.digest offer.digest
    if b
    then
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
          self.offers k
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Offer) self.offers k
      let v := index_mut_back { offer with running := o2.running }
      let (o3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Offer) v k
      let b1 := core.option.Option.is_none self.due
      if b1
      then
        let v1 := index_mut_back1 { o3 with fresh := true }
        ok { self with offers := v1, due := (some due) }
      else
        let v1 := index_mut_back1 { o3 with fresh := true }
        ok { self with offers := v1 }
    else
      let (o2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Offer) self.offers k
      let b1 := core.option.Option.is_none self.due
      if b1
      then
        let v := index_mut_back { o2 with fresh := true }
        ok { self with offers := v, due := (some due) }
      else
        let v := index_mut_back { o2 with fresh := true }
        ok { self with offers := v }

/-- [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnMut<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure#1}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
  (c : core.Want.blocked.closure_1)
  (tupled_args : (Std.U32 × core.time.Duration)) :
  Result (Bool × core.Want.blocked.closure_1)
  := do
  let (i, _) := tupled_args
  ok (i != c, c)

/-- [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnOnce<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure#1}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool.call_once
  (c : core.Want.blocked.closure_1) (p : (Std.U32 × core.time.Duration)) :
  Result Bool
  := do
  let (b, _) ←
    core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
      c p
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnOnce<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure#1}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool
  : core.ops.function.FnOnce core.Want.blocked.closure_1 (Std.U32 ×
  core.time.Duration) Bool := {
  call_once :=
    core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnMut<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure#1}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool
  : core.ops.function.FnMut core.Want.blocked.closure_1 (Std.U32 ×
  core.time.Duration) Bool := {
  FnOnceInst :=
    core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool
  call_mut :=
    core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnMut<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.blocked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
  (c : core.Want.blocked.closure)
  (tupled_args : (Std.U32 × core.time.Duration)) :
  Result (Bool × core.Want.blocked.closure)
  := do
  let (i, _) := tupled_args
  ok (decide (i = c), c)

/-- [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnOnce<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.blocked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool.call_once
  (c : core.Want.blocked.closure) (p : (Std.U32 × core.time.Duration)) :
  Result Bool
  := do
  let (b, _) ←
    core.Want.blocked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
      c p
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnOnce<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.blocked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool
  : core.ops.function.FnOnce core.Want.blocked.closure (Std.U32 ×
  core.time.Duration) Bool := {
  call_once :=
    core.Want.blocked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::blocked::{impl core::ops::function::FnMut<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Want}::blocked::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.blocked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool
  : core.ops.function.FnMut core.Want.blocked.closure (Std.U32 ×
  core.time.Duration) Bool := {
  FnOnceInst :=
    core.Want.blocked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool
  call_mut :=
    core.Want.blocked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::Want}::blocked]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Want.blocked_loop0.body
  (v : alloc.vec.Vec (Std.U32 × core.time.Duration))
  (iter : core.ops.range.Range Std.Usize) (due : core.time.Duration) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × core.time.Duration)
    core.time.Duration)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done due)
  | some k =>
    let (_, d) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        core.time.Duration)) v k
    let due1 ←
      core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd due d
    ok (cont (iter1, due1))

/-- [chain_relay::core::{chain_relay::core::Want}::blocked]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Want.blocked_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × core.time.Duration)) (due : core.time.Duration)
  :
  Result core.time.Duration
  := do
  loop
    (fun (iter1, due1) => core.Want.blocked_loop0.body v iter1 due1)
    (iter, due)

/-- [chain_relay::core::{chain_relay::core::Want}::blocked]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Want.blocked_loop1.body
  (v : alloc.vec.Vec (Std.U32 × core.time.Duration))
  (iter : core.ops.range.Range Std.Usize) (due : core.time.Duration) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × core.time.Duration)
    core.time.Duration)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done due)
  | some k =>
    let (_, d) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        core.time.Duration)) v k
    let due1 ←
      core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd due d
    ok (cont (iter1, due1))

/-- [chain_relay::core::{chain_relay::core::Want}::blocked]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Want.blocked_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Std.U32 × core.time.Duration)) (due : core.time.Duration)
  :
  Result core.time.Duration
  := do
  loop
    (fun (iter1, due1) => core.Want.blocked_loop1.body v iter1 due1)
    (iter, due)

/-- [chain_relay::core::{chain_relay::core::Want}::blocked]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.blocked
  (self : core.Want) (now : core.time.Duration) (peer : Std.U32) :
  Result core.Want
  := do
  let s := alloc.vec.Vec.deref self.given
  let i ← core.slice.Slice.iter s
  let (gave, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      core.Want.blocked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool
      i peer
  let v ←
    alloc.vec.Vec.retain Global
      core.Want.blocked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool
      self.given peer
  if gave
  then
    let b ← alloc.vec.Vec.is_empty Global v
    let due ← if b
              then ok now
              else core.time.Duration.ZERO
    let i1 := alloc.vec.Vec.len v
    let due1 ← core.Want.blocked_loop0 { start := 0#usize, «end» := i1 } v due
    ok { self with due := (some due1), given := v }
  else
    let b := core.option.Option.is_some self.parked
    if b
    then
      let b1 ← alloc.vec.Vec.is_empty Global v
      if b1
      then
        let b2 ← alloc.vec.Vec.is_empty Global v
        let due ← if b2
                  then ok now
                  else core.time.Duration.ZERO
        let i1 := alloc.vec.Vec.len v
        let due1 ←
          core.Want.blocked_loop1 { start := 0#usize, «end» := i1 } v due
        ok { self with due := (some due1), given := v }
      else ok { self with given := v }
    else ok { self with given := v }

/-- [chain_relay::core::{chain_relay::core::Want}::rest::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::rest::{closure}}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.rest.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  (c : core.Want.rest.closure) (tupled_args : core.Offer) :
  Result (Bool × core.Want.rest.closure)
  := do
  ok (tupled_args.running, c)

/-- [chain_relay::core::{chain_relay::core::Want}::rest::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::rest::{closure}}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.rest.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  (c : core.Want.rest.closure) (o : core.Offer) : Result Bool := do
  let (b, _) ←
    core.Want.rest.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::rest::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::rest::{closure}}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.rest.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool :
  core.ops.function.FnOnce core.Want.rest.closure core.Offer Bool := {
  call_once :=
    core.Want.rest.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Want}::rest::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Want}::rest::{closure}}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.rest.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool :
  core.ops.function.FnMut core.Want.rest.closure core.Offer Bool := {
  FnOnceInst :=
    core.Want.rest.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
  call_mut :=
    core.Want.rest.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::Want}::rest]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.rest (self : core.Want) : Result core.Want := do
  let s := alloc.vec.Vec.deref self.offers
  let i ← core.slice.Slice.iter s
  let (b, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      core.Want.rest.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool i
      ()
  if b
  then ok self
  else
    ok
      {
        self
          with
          due := none, reach := 0#usize, asked := (alloc.vec.Vec.new Std.U32)
      }

/-- [chain_relay::core::{chain_relay::core::Want}::is_due]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Want.is_due
  (self : core.Want) (now : core.time.Duration) : Result Bool := do
  match self.due with
  | none => ok false
  | some due =>
    core.cmp.PartialOrd.le.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration due now

/-- [chain_relay::core::{chain_relay::core::PeerState}::new]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.new : Result core.PeerState := do
  let d ← core.time.Duration.ZERO
  ok
    {
      blocked := false,
      votes := (alloc.vec.Vec.new core.Vote),
      announced := (alloc.vec.Vec.new wire.Slot),
      failed := 0#u64,
      since := core.num.Usize.MAX,
      asked := 0#u64,
      turned := (0#u64, 0#u64),
      heard := d,
      cycle := 0#u64,
      credit := core.num.U64.MAX,
      mark := 0#u64
    }

/-- [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure#1}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
  (c : core.PeerState.forget.closure_1) (tupled_args : core.Vote) :
  Result (Bool × core.PeerState.forget.closure_1)
  := do
  let b ← wire.Slot.covers c tupled_args.slot
  ok (¬ b, c)

/-- [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure#1}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
  (c : core.PeerState.forget.closure_1) (v : core.Vote) : Result Bool := do
  let (b, _) ←
    core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
      c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure#1}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  : core.ops.function.FnOnce core.PeerState.forget.closure_1 core.Vote Bool
  := {
  call_once :=
    core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure#1}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
  : core.ops.function.FnMut core.PeerState.forget.closure_1 core.Vote Bool := {
  FnOnceInst :=
    core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  call_mut :=
    core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.forget.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
  (c : core.PeerState.forget.closure) (tupled_args : wire.Slot) :
  Result (Bool × core.PeerState.forget.closure)
  := do
  let b ← wire.Slot.covers c tupled_args
  ok (¬ b, c)

/-- [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.forget.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
  (c : core.PeerState.forget.closure) (s : wire.Slot) : Result Bool := do
  let (b, _) ←
    core.PeerState.forget.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
      c s
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.forget.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool
  : core.ops.function.FnOnce core.PeerState.forget.closure wire.Slot Bool := {
  call_once :=
    core.PeerState.forget.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::forget::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::PeerState}::forget::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.forget.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool
  : core.ops.function.FnMut core.PeerState.forget.closure wire.Slot Bool := {
  FnOnceInst :=
    core.PeerState.forget.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool
  call_mut :=
    core.PeerState.forget.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::PeerState}::forget]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.forget
  (self : core.PeerState) (slot : wire.Slot) : Result core.PeerState := do
  let v ←
    alloc.vec.Vec.retain Global
      core.PeerState.forget.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool
      self.announced slot
  let v1 ←
    alloc.vec.Vec.retain Global
      core.PeerState.forget.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
      self.votes slot
  ok { self with votes := v1, announced := v }

/-- [chain_relay::core::same]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.same (a : bytes.bytes.Bytes) (b : Slice Std.U8) : Result Bool := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref a
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
      Std.U8) s ()
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 b

/-- [chain_relay::core::{chain_relay::core::PeerState}::voted::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::voted::{closure}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.voted.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
  (c : core.PeerState.voted.closure) (tupled_args : core.Vote) :
  Result (Bool × core.PeerState.voted.closure)
  := do
  let b ← core.same tupled_args.subject c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::PeerState}::voted::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::voted::{closure}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.voted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
  (c : core.PeerState.voted.closure) (v : core.Vote) : Result Bool := do
  let (b, _) ←
    core.PeerState.voted.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
      c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::voted::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::voted::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.voted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  : core.ops.function.FnOnce core.PeerState.voted.closure core.Vote Bool := {
  call_once :=
    core.PeerState.voted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::voted::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::voted::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.voted.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
  : core.ops.function.FnMut core.PeerState.voted.closure core.Vote Bool := {
  FnOnceInst :=
    core.PeerState.voted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  call_mut :=
    core.PeerState.voted.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::PeerState}::voted]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.voted
  (self : core.PeerState) (subject : Slice Std.U8) :
  Result (Option Std.Usize)
  := do
  let s := alloc.vec.Vec.deref self.votes
  let i ← core.slice.Slice.iter s
  let (o, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      core.PeerState.voted.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
      i subject
  ok o

/-- [chain_relay::core::{chain_relay::core::PeerState}::early::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::early::{closure}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.early.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
  (c : core.PeerState.early.closure) (tupled_args : core.Vote) :
  Result (Bool × core.PeerState.early.closure)
  := do
  if tupled_args.early
  then ok (decide (tupled_args.slot.view >= c), c)
  else ok (false, c)

/-- [chain_relay::core::{chain_relay::core::PeerState}::early::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::early::{closure}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.early.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
  (c : core.PeerState.early.closure) (v : core.Vote) : Result Bool := do
  let (b, _) ←
    core.PeerState.early.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
      c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::early::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::early::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.early.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  : core.ops.function.FnOnce core.PeerState.early.closure core.Vote Bool := {
  call_once :=
    core.PeerState.early.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::PeerState}::early::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::PeerState}::early::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.early.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
  : core.ops.function.FnMut core.PeerState.early.closure core.Vote Bool := {
  FnOnceInst :=
    core.PeerState.early.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  call_mut :=
    core.PeerState.early.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
}

/-- [chain_relay::core::{chain_relay::core::PeerState}::early]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.PeerState.early
  (self : core.PeerState) (view : Std.U64) : Result Bool := do
  let s := alloc.vec.Vec.deref self.votes
  let i ← core.slice.Slice.iter s
  let (b, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      core.PeerState.early.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
      i view
  ok b

/-- [chain_relay::core::{chain_relay::core::Turn}::meet]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Turn.meet
  (self : core.Turn) (step : Std.U64) (w : Std.Usize) (k : Std.Usize) :
  Result core.Turn
  := do
  let (o, ahead) ←
    match self.first with
    | none => ok (none, true)
    | some first => let (i, _, _) := first
                    ok (self.first, decide (step < i))
  if ahead
  then ok { self with first := (some (step, w, k)) }
  else ok { self with first := o }

/-- [chain_relay::core::noted::{impl core::ops::function::FnMut<(&'_ (u32, chain_relay::wire::Slot),), bool> for chain_relay::core::noted::{closure}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.noted.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32SlotBool.call_mut
  (c : core.noted.closure) (tupled_args : (Std.U32 × wire.Slot)) :
  Result (Bool × core.noted.closure)
  := do
  let (i, _) := tupled_args
  ok (decide (i = c), c)

/-- [chain_relay::core::noted::{impl core::ops::function::FnOnce<(&'_ (u32, chain_relay::wire::Slot),), bool> for chain_relay::core::noted::{closure}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.noted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32SlotBool.call_once
  (c : core.noted.closure) (p : (Std.U32 × wire.Slot)) : Result Bool := do
  let (b, _) ←
    core.noted.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32SlotBool.call_mut
      c p
  ok b

/-- Trait implementation: [chain_relay::core::noted::{impl core::ops::function::FnOnce<(&'_ (u32, chain_relay::wire::Slot),), bool> for chain_relay::core::noted::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.noted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32SlotBool :
  core.ops.function.FnOnce core.noted.closure (Std.U32 × wire.Slot) Bool := {
  call_once :=
    core.noted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32SlotBool.call_once
}

/-- Trait implementation: [chain_relay::core::noted::{impl core::ops::function::FnMut<(&'_ (u32, chain_relay::wire::Slot),), bool> for chain_relay::core::noted::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.noted.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32SlotBool :
  core.ops.function.FnMut core.noted.closure (Std.U32 × wire.Slot) Bool := {
  FnOnceInst :=
    core.noted.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32SlotBool
  call_mut :=
    core.noted.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32SlotBool.call_mut
}

/-- [chain_relay::core::noted]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.noted
  (list : Slice (Std.U32 × wire.Slot)) (peer : Std.U32) :
  Result (Option wire.Slot)
  := do
  let i ← core.slice.Slice.iter list
  let (o, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      core.noted.closure.Insts.CoreOpsFunctionFnMutTupleSharedPairU32SlotBool i
      peer
  match o with
  | none => ok none
  | some k => let (_, s) ← Slice.index_usize list k
              ok (some s)

/-- [chain_relay::core::bump]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.bump (count : Std.U64) : Result Std.U64 := do
  ok (core.num.U64.saturating_add count 1#u64)

/-- [chain_relay::core::add]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.add
  (set : alloc.vec.Vec Std.U32) (peer : Std.U32) :
  Result (Bool × (alloc.vec.Vec Std.U32))
  := do
  let s := alloc.vec.Vec.deref set
  let b ← core.slice.Slice.contains core.cmp.PartialEqU32 s peer
  if b
  then ok (false, set)
  else let set1 ← alloc.vec.Vec.push set peer
       ok (true, set1)

/-- [chain_relay::core::put]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.put_loop.body
  {T : Type} («at» : Std.Usize) (list : alloc.vec.Vec T) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec T) × Std.Usize) (alloc.vec.Vec T))
  := do
  if i > «at»
  then
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut list)
    let i1 ← i - 1#usize
    let s1 ← core.slice.Slice.swap s i1 i
    let i2 ← i - 1#usize
    let list1 := deref_mut_back s1
    ok (cont (list1, i2))
  else ok (done list)

/-- [chain_relay::core::put]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.put_loop
  {T : Type} (list : alloc.vec.Vec T) («at» : Std.Usize) (i : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  loop
    (fun (list1, i1) => core.put_loop.body «at» list1 i1)
    (list, i)

/-- [chain_relay::core::put]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.put
  {T : Type} (list : alloc.vec.Vec T) («at» : Std.Usize) (item : T) :
  Result (alloc.vec.Vec T)
  := do
  let i := alloc.vec.Vec.len list
  let list1 ← alloc.vec.Vec.push list item
  core.put_loop list1 «at» i

/-- [chain_relay::core::add_slot::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::add_slot::{closure}<'_0>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.add_slot.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
  (c : core.add_slot.closure) (tupled_args : wire.Slot) :
  Result (Bool × core.add_slot.closure)
  := do
  let b ← wire.Slot.below c tupled_args
  ok (b, c)

/-- [chain_relay::core::add_slot::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::add_slot::{closure}<'_0>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.add_slot.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
  (c : core.add_slot.closure) (s : wire.Slot) : Result Bool := do
  let (b, _) ←
    core.add_slot.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
      c s
  ok b

/-- Trait implementation: [chain_relay::core::add_slot::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::add_slot::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.add_slot.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool :
  core.ops.function.FnOnce core.add_slot.closure wire.Slot Bool := {
  call_once :=
    core.add_slot.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
}

/-- Trait implementation: [chain_relay::core::add_slot::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::add_slot::{closure}<'_0>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.add_slot.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool :
  core.ops.function.FnMut core.add_slot.closure wire.Slot Bool := {
  FnOnceInst :=
    core.add_slot.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool
  call_mut :=
    core.add_slot.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
}

/-- [chain_relay::core::add_slot]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.add_slot
  (list : alloc.vec.Vec wire.Slot) (slot : wire.Slot) :
  Result (alloc.vec.Vec wire.Slot)
  := do
  let s := alloc.vec.Vec.deref list
  let b ← core.slice.Slice.contains wire.Slot.Insts.CoreCmpPartialEqSlot s slot
  if b
  then ok list
  else
    let s1 := alloc.vec.Vec.deref list
    let i ← core.slice.Slice.iter s1
    let (o, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
        core.add_slot.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool i
        slot
    let i1 := alloc.vec.Vec.len list
    let «at» ← lift (core.option.Option.unwrap_or o i1)
    core.put list «at» slot

/-- [chain_relay::core::ones::{impl core::ops::function::FnMut<(&'_ &'_ bool,), bool> for chain_relay::core::ones::{closure}}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.ones.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedBoolBool.call_mut
  (c : core.ones.closure) (tupled_args : Bool) :
  Result (Bool × core.ones.closure)
  := do
  ok (tupled_args, c)

/-- [chain_relay::core::ones::{impl core::ops::function::FnOnce<(&'_ &'_ bool,), bool> for chain_relay::core::ones::{closure}}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.ones.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedBoolBool.call_once
  (c : core.ones.closure) (b : Bool) : Result Bool := do
  let (b1, _) ←
    core.ones.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedBoolBool.call_mut
      c b
  ok b1

/-- Trait implementation: [chain_relay::core::ones::{impl core::ops::function::FnOnce<(&'_ &'_ bool,), bool> for chain_relay::core::ones::{closure}}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.ones.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedBoolBool :
  core.ops.function.FnOnce core.ones.closure Bool Bool := {
  call_once :=
    core.ones.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedBoolBool.call_once
}

/-- Trait implementation: [chain_relay::core::ones::{impl core::ops::function::FnMut<(&'_ &'_ bool,), bool> for chain_relay::core::ones::{closure}}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.ones.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedBoolBool :
  core.ops.function.FnMut core.ones.closure Bool Bool := {
  FnOnceInst :=
    core.ones.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedBoolBool
  call_mut :=
    core.ones.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedBoolBool.call_mut
}

/-- [chain_relay::core::ones]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.ones (bits : Slice Bool) : Result Std.Usize := do
  let i ← core.slice.Slice.iter bits
  let f ←
    core.iter.traits.iterator.Iterator.filter.default
      (core.iter.traits.iterator.IteratorSliceIter Bool)
      core.ones.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedBoolBool i
      ()
  core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
    (core.iter.traits.iterator.IteratorSliceIter Bool)
    core.ones.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedBoolBool f

/-- [chain_relay::core::sooner]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.sooner
  (time : Option core.time.Duration) (other : core.time.Duration) :
  Result (Option core.time.Duration)
  := do
  match time with
  | none => ok (some other)
  | some time1 =>
    let d ←
      core.cmp.Ord.min.trait_default core.time.Duration.Insts.CoreCmpOrd time1
        other
    ok (some d)

/-- [chain_relay::core::cost]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.cost (count : Std.Usize) (parts : Std.Usize) : Result Std.Usize := do
  let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize count parts
  let i1 ← core.WHOLE
  let i2 ← i * i1
  core.num.Usize.div_ceil i2 parts

/-- [chain_relay::core::list_digest]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.list_digest
  {H : Type} (extHashInst : ext.Hash H) (subject : Slice Std.U8)
  (frame : Slice Std.U8) (digests : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len frame
  let i1 ← lift (UScalar.cast .U64 i)
  let a ← lift (core.num.U64.to_be_bytes i1)
  let s ← lift (Array.to_slice a)
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ core.LIST, subject, s, frame, digests ]))
  extHashInst.of s1

/-- [chain_relay::core::part_digest]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.part_digest
  {H : Type} (extHashInst : ext.Hash H) (part : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ core.PART, part ]))
  extHashInst.of s

/-- [chain_relay::core::message_digest]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.message_digest
  {H : Type} (extHashInst : ext.Hash H) (message : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ message ]))
  extHashInst.of s

/-- [chain_relay::core::order_toss]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.order_toss
  {H : Type} (extHashInst : ext.Hash H) (secret : Std.U64) (peer : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U64.to_be_bytes secret)
  let s ← lift (Array.to_slice a)
  let a1 ← lift (core.num.U32.to_be_bytes peer)
  let s1 ← lift (Array.to_slice a1)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ core.ORDER, s, s1 ]))
  extHashInst.of s2

/-- [chain_relay::core::widen]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.widen_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize bytes1 j
    let i1 ← lift (core.convert.num.FromU64U8.from i)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_relay::core::widen]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.widen_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64)
  (bytes1 : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => core.widen_loop.body bytes1 iter1 out1)
    (iter, out)

/-- [chain_relay::core::widen]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.widen
  (out : alloc.vec.Vec Std.U64) (bytes1 : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len bytes1
  core.widen_loop { start := 0#usize, «end» := i } out bytes1

/-- [chain_relay::core::fingerprint]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.fingerprint
  {H : Type} (extHashInst : ext.Hash H) (salt : Slice Std.U8)
  (part : Slice Std.U8) :
  Result (Array Std.U8 8#usize)
  := do
  let out := Array.repeat 8#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    lift (Array.to_slice (Array.make 3#usize [ core.FINGERPRINT, salt, part ]))
  let v ← extHashInst.of s1
  let s2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := wire.PRINT }
  let s3 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s2
  ok (to_slice_mut_back s3)

/-- [chain_relay::core::missing]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.missing_loop.body
  {H : Type} (extHashInst : ext.Hash H)
  (digests : Slice (alloc.vec.Vec Std.U8)) (salt : Slice Std.U8)
  (bits : Slice Bool) (prints : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Bool)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × Std.Usize) (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let b ← Slice.index_usize bits i
    if b
    then
      let i1 ← «at» + wire.PRINT
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) prints
          { start := «at», «end» := i1 }
      let v ← Slice.index_usize digests i
      let s1 := alloc.vec.Vec.deref v
      let a ← core.fingerprint extHashInst salt s1
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let b1 ←
        core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s2
      let out1 ← alloc.vec.Vec.push out b1
      let at1 ← «at» + wire.PRINT
      ok (cont (iter1, out1, at1))
    else let out1 ← alloc.vec.Vec.push out true
         ok (cont (iter1, out1, «at»))

/-- [chain_relay::core::missing]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.missing_loop
  {H : Type} (extHashInst : ext.Hash H) (iter : core.ops.range.Range Std.Usize)
  (digests : Slice (alloc.vec.Vec Std.U8)) (salt : Slice Std.U8)
  (bits : Slice Bool) (prints : Slice Std.U8) (out : alloc.vec.Vec Bool)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, out1, at1) => core.missing_loop.body extHashInst digests salt
      bits prints iter1 out1 at1)
    (iter, out, «at»)

/-- [chain_relay::core::missing]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.missing
  {H : Type} (extHashInst : ext.Hash H)
  (digests : Slice (alloc.vec.Vec Std.U8)) (salt : Slice Std.U8)
  (bits : Slice Bool) (prints : Slice Std.U8) :
  Result (alloc.vec.Vec Bool)
  := do
  let i := Slice.len bits
  let out := alloc.vec.Vec.with_capacity Bool i
  let i1 := Slice.len bits
  core.missing_loop extHashInst { start := 0#usize, «end» := i1 } digests salt
    bits prints out 0#usize

/-- [chain_relay::core::digests]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.digests_loop.body
  {H : Type} (extHashInst : ext.Hash H) (parts : Slice Std.U8)
  (part : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (each : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)) ((alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (each, all))
  | some i =>
    let i1 ← i * part
    let i2 ← i + 1#usize
    let i3 ← i2 * part
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) parts { start := i1, «end» := i3 }
    let digest ← core.part_digest extHashInst s
    let s1 := alloc.vec.Vec.deref digest
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s1
    let each1 ← alloc.vec.Vec.push each digest
    ok (cont (iter1, each1, all1))

/-- [chain_relay::core::digests]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.digests_loop
  {H : Type} (extHashInst : ext.Hash H) (iter : core.ops.range.Range Std.Usize)
  (parts : Slice Std.U8) (part : Std.Usize)
  (each : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (all : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, each1, all1) => core.digests_loop.body extHashInst parts part
      iter1 each1 all1)
    (iter, each, all)

/-- [chain_relay::core::digests]:
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.digests
  {H : Type} (extHashInst : ext.Hash H) (parts : Slice Std.U8)
  (count : Std.Usize) (part : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec Std.U8))
  := do
  core.digests_loop extHashInst { start := 0#usize, «end» := count } parts part
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) (alloc.vec.Vec.new Std.U8)

/-- [chain_relay::core::other]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.other
  (input : Slice Std.U8)
  (given : alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  match given with
  | alloc.borrow.Cow.Borrowed bytes1 =>
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 bytes1 input
    if b
    then ok none
    else let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 bytes1
         ok (some v)
  | alloc.borrow.Cow.Owned bytes1 => ok (some bytes1)

/-- [chain_relay::core::join]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.join_loop0.body
  (parts : Slice (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (digests : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digests)
  | some i =>
    let (_, v) ← Slice.index_usize parts i
    let s := alloc.vec.Vec.deref v
    let digests1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 digests s
    ok (cont (iter1, digests1))

/-- [chain_relay::core::join]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.join_loop0
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)))
  (digests : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, digests1) => core.join_loop0.body parts iter1 digests1)
    (iter, digests)

/-- [chain_relay::core::join]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.join_loop1.body
  (parts : Slice (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (b, _) ← Slice.index_usize parts i
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [chain_relay::core::join]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.join_loop1
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => core.join_loop1.body parts iter1 out1)
    (iter, out)

/-- [chain_relay::core::join]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.join
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (layout1 : L) (n : Std.Usize) (offer : core.Offer)
  (parts : Slice (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) :
  Result (Option bytes.bytes.Bytes)
  := do
  let i := Slice.len parts
  let digests ←
    core.join_loop0 { start := 0#usize, «end» := i } parts (alloc.vec.Vec.new
      Std.U8)
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref offer.subject
  let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref offer.frame
  let s2 := alloc.vec.Vec.deref digests
  let v ← core.list_digest extHashInst s s1 s2
  let s3 := alloc.vec.Vec.deref v
  let b ← core.same offer.digest s3
  if b
  then
    let s4 ←
      bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref offer.subject
    let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    let s5 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref offer.frame
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s5
        { «end» := offer.shape.head }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
    let i1 := Slice.len parts
    let out2 ← core.join_loop1 { start := 0#usize, «end» := i1 } parts out1
    let s7 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref offer.frame
    let i2 ← bytes.bytes.Bytes.len offer.frame
    let i3 ← i2 - offer.shape.tail
    let s8 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s7
        { start := i3 }
    let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s8
    let i4 ← bytes.bytes.Bytes.len offer.subject
    let arranged ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out3 { start := i4 }
    let o ← layoutLayoutInst.restore layout1 n arranged
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o1 ← core.other arranged val
      let out4 ←
        match o1 with
        | none => ok out3
        | some body =>
          do
          let s9 ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref
              offer.subject
          let out5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s9
          let s10 := alloc.vec.Vec.deref body
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s10
      let b1 ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from out4
      ok (some b1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        bytes.bytes.Bytes residual
  else ok none

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::new]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.new_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (peers : alloc.vec.Vec core.PeerState) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    core.PeerState)) (alloc.vec.Vec core.PeerState))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done peers)
  | some _ =>
    let ps ← core.PeerState.new
    let peers1 ← alloc.vec.Vec.push peers ps
    ok (cont (iter1, peers1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::new]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (peers : alloc.vec.Vec core.PeerState) :
  Result (alloc.vec.Vec core.PeerState)
  := do
  loop
    (fun (iter1, peers1) => core.Relay.new_loop.body iter1 peers1)
    (iter, peers)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::new]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.new
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (settings : core.Settings) (layout1 : L) (epoch : Std.U64)
  (n : Std.Usize) (me : Option Std.U32) (payload : Std.Usize)
  (seed : Array Std.U8 32#usize) :
  Result (core.Relay L H)
  := do
  massert (n >= 1#usize)
  let i ← extHashInst.SIZE
  massert (i >= 32#usize)
  let peers ←
    core.Relay.new_loop { start := 0#usize, «end» := n } (alloc.vec.Vec.new
      core.PeerState)
  let c ← core.Counts.Insts.CoreDefaultDefault.default
  let d ← core.time.Duration.ZERO
  ok
    {
      settings,
      layout := layout1,
      epoch,
      n,
      me,
      payload,
      seed,
      finalized := none,
      held := (alloc.vec.Vec.new wire.Slot),
      reached := 0#u64,
      owed := 0#u64,
      replay := none,
      kept := (alloc.vec.Vec.new core.Kept),
      waiting := (alloc.vec.Vec.new core.Waiting),
      earned := 0#u64,
      free_at := d,
      cycle := 0#u64,
      outer := 0#u64,
      wants := (alloc.vec.Vec.new core.Want),
      peers,
      step := 0#u64,
      turn := none,
      goals :=
        (alloc.vec.Vec.new
          (Std.U32
          ×
          wire.Slot),
          alloc.vec.Vec.new
          (Std.U32
          ×
          wire.Slot)),
      actions := (alloc.vec.Vec.new core.Action),
      counts := c,
      hasher := ()
    }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::take]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.take
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result ((alloc.vec.Vec core.Action) × (core.Relay L H))
  := do
  let (v, v1) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault core.Action)
      self.actions
  ok (v, { self with actions := v1 })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::take_counts]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.take_counts
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result (core.Counts × (core.Relay L H))
  := do
  let (c, c1) ← core.mem.take core.Counts.Insts.CoreDefaultDefault self.counts
  ok (c, { self with counts := c1 })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::wake]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.wake_loop0.body
  (v : alloc.vec.Vec core.Want) (iter : core.ops.range.Range Std.Usize)
  (wake : Option core.time.Duration) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    core.time.Duration)) (Option core.time.Duration))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wake)
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v w
    match w1.due with
    | none => ok (cont (iter1, wake))
    | some due => let wake1 ← core.sooner wake due
                  ok (cont (iter1, wake1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::wake]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.wake_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want)
  (wake : Option core.time.Duration) :
  Result (Option core.time.Duration)
  := do
  loop
    (fun (iter1, wake1) => core.Relay.wake_loop0.body v iter1 wake1)
    (iter, wake)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::wake]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.wake_loop1.body
  (v : alloc.vec.Vec core.Waiting) (d : core.time.Duration)
  (iter : core.ops.range.Range Std.Usize) (wake : Option core.time.Duration) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option
    core.time.Duration)) (Option core.time.Duration))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wake)
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Waiting)
        v i
    let d1 ←
      core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd w.ready d
    let wake1 ← core.sooner wake d1
    ok (cont (iter1, wake1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::wake]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.wake_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Waiting)
  (d : core.time.Duration) (wake : Option core.time.Duration) :
  Result (Option core.time.Duration)
  := do
  loop
    (fun (iter1, wake1) => core.Relay.wake_loop1.body v d iter1 wake1)
    (iter, wake)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::wake]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.wake
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result (Option core.time.Duration)
  := do
  let wake ←
    match self.turn with
    | none => ok self.replay
    | some turn => core.sooner self.replay turn
  let i := alloc.vec.Vec.len self.wants
  let wake1 ←
    core.Relay.wake_loop0 { start := 0#usize, «end» := i } self.wants wake
  let i1 := alloc.vec.Vec.len self.waiting
  core.Relay.wake_loop1 { start := 0#usize, «end» := i1 } self.waiting
    self.free_at wake1

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.stored_loop0.body
  (v : alloc.vec.Vec core.Kept) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept) v k
    let sum1 ← lift (core.num.Usize.saturating_add sum k1.held)
    ok (cont (iter1, sum1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.stored_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Kept)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => core.Relay.stored_loop0.body v iter1 sum1)
    (iter, sum)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop body 2:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.stored_loop1_loop0.body
  (v : alloc.vec.Vec core.PeerState) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v i
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Vote)
        ps.votes k
    let i1 ← bytes.bytes.Bytes.len v1.message
    let sum1 ← lift (core.num.Usize.saturating_add sum i1)
    ok (cont (iter1, sum1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop 2:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.stored_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.PeerState)
  (sum : Std.Usize) (i : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => core.Relay.stored_loop1_loop0.body v i iter1 sum1)
    (iter, sum)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.stored_loop1.body
  (v : alloc.vec.Vec core.PeerState) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v i
    let i1 := alloc.vec.Vec.len ps.votes
    let sum1 ←
      core.Relay.stored_loop1_loop0 { start := 0#usize, «end» := i1 } v sum i
    ok (cont (iter1, sum1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.stored_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.PeerState)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => core.Relay.stored_loop1.body v iter1 sum1)
    (iter, sum)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop body 4:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.stored_loop2_loop0.body
  (v : alloc.vec.Vec core.Want) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v w
    let offer ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        w1.offers k
    let i ← bytes.bytes.Bytes.len offer.subject
    let i1 ← lift (core.num.Usize.saturating_add sum i)
    let i2 ← bytes.bytes.Bytes.len offer.frame
    let sum1 ← lift (core.num.Usize.saturating_add i1 i2)
    ok (cont (iter1, sum1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop 4:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.stored_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want)
  (sum : Std.Usize) (w : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => core.Relay.stored_loop2_loop0.body v w iter1 sum1)
    (iter, sum)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop body 3:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.stored_loop2.body
  (v : alloc.vec.Vec core.Want) (iter : core.ops.range.Range Std.Usize)
  (sum : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v w
    let i := alloc.vec.Vec.len w1.offers
    let sum1 ←
      core.Relay.stored_loop2_loop0 { start := 0#usize, «end» := i } v sum w
    ok (cont (iter1, sum1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]: loop 3:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.stored_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want)
  (sum : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, sum1) => core.Relay.stored_loop2.body v iter1 sum1)
    (iter, sum)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stored]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.stored
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len self.kept
  let sum ←
    core.Relay.stored_loop0 { start := 0#usize, «end» := i } self.kept 0#usize
  let i1 := alloc.vec.Vec.len self.peers
  let sum1 ←
    core.Relay.stored_loop1 { start := 0#usize, «end» := i1 } self.peers sum
  let i2 := alloc.vec.Vec.len self.wants
  core.Relay.stored_loop2 { start := 0#usize, «end» := i2 } self.wants sum1

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::faults]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.faults
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result Std.Usize
  := do
  let i ← self.n - 1#usize
  i / 3#usize

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::share]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.share
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result (Option Std.U64)
  := do
  let cf ←
    core.option.Option.Insts.CoreOpsTry_traitTry.branch self.settings.share
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ←
      core.num.nonzero.NonZero.get
        U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner val
    let i1 ← lift (core.convert.num.FromU64U32.from i)
    ok (some i1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      Std.U64 residual

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::holds]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.holds
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) :
  Result Bool
  := do
  let i ← lift (core.option.Option.unwrap_or self.finalized 0#u64)
  if slot.view <= i
  then ok true
  else
    let s := alloc.vec.Vec.deref self.held
    core.slice.Slice.contains wire.Slot.Insts.CoreCmpPartialEqSlot s slot

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::place]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.place_loop.body
  (v : alloc.vec.Vec core.Want) (slot : wire.Slot) (low : Std.Usize)
  (high : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if low < high
  then
    let i ← high - low
    let i1 ← i / 2#usize
    let middle ← low + i1
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v
        middle
    let b ← wire.Slot.below w.slot slot
    if b
    then let low1 ← middle + 1#usize
         ok (cont (low1, high))
    else ok (cont (low, middle))
  else ok (done low)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::place]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.place_loop
  (v : alloc.vec.Vec core.Want) (slot : wire.Slot) (low : Std.Usize)
  (high : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => core.Relay.place_loop.body v slot low1 high1)
    (low, high)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::place]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.place
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) :
  Result Std.Usize
  := do
  let high := alloc.vec.Vec.len self.wants
  core.Relay.place_loop self.wants slot 0#usize high

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::wanted]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.wanted
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) :
  Result (Option Std.Usize)
  := do
  let w ← core.Relay.place layoutLayoutInst extHashInst self slot
  let i := alloc.vec.Vec.len self.wants
  let b : Bool ←
    if w < i
    then
      do
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self.wants w
      wire.Slot.Insts.CoreCmpPartialEqSlot.eq w1.slot slot
    else ok false
  core.bool.Bool.then_some b w

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::admit]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.admit_loop.body
  {L : Type} {H : Type} (peer : Std.U32) (self : core.Relay L H) :
  Result (ControlFlow (core.Relay L H) (core.Settings × L × Std.U64 × Std.Usize
    × (Option Std.U32) × Std.Usize × (Array Std.U8 32#usize) × (Option Std.U64)
    × (alloc.vec.Vec wire.Slot) × Std.U64 × Std.U64 × (Option
    core.time.Duration) × (alloc.vec.Vec core.Kept) × (alloc.vec.Vec
    core.Waiting) × Std.U64 × core.time.Duration × Std.U64 × Std.U64 ×
    (alloc.vec.Vec core.Want) × (alloc.vec.Vec core.PeerState) × Std.U64 ×
    (Option core.time.Duration) × ((alloc.vec.Vec (Std.U32 × wire.Slot)) ×
    (alloc.vec.Vec (Std.U32 × wire.Slot))) × (alloc.vec.Vec core.Action) ×
    core.Counts × (core.marker.PhantomData H)))
  := do
  let i := alloc.vec.Vec.len self.peers
  let i1 ← lift (UScalar.cast .Usize peer)
  if i <= i1
  then
    let ps ← core.PeerState.new
    let v ← alloc.vec.Vec.push self.peers ps
    ok (cont { self with peers := v })
  else
    ok (done (self.settings, self.layout, self.epoch, self.n, self.me,
      self.payload, self.seed, self.finalized, self.held, self.reached,
      self.owed, self.replay, self.kept, self.waiting, self.earned,
      self.free_at, self.cycle, self.outer, self.wants, self.peers, self.step,
      self.turn, self.goals, self.actions, self.counts, self.hasher))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::admit]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.admit_loop
  {L : Type} {H : Type} (self : core.Relay L H) (peer : Std.U32) :
  Result (core.Settings × L × Std.U64 × Std.Usize × (Option Std.U32) ×
    Std.Usize × (Array Std.U8 32#usize) × (Option Std.U64) × (alloc.vec.Vec
    wire.Slot) × Std.U64 × Std.U64 × (Option core.time.Duration) ×
    (alloc.vec.Vec core.Kept) × (alloc.vec.Vec core.Waiting) × Std.U64 ×
    core.time.Duration × Std.U64 × Std.U64 × (alloc.vec.Vec core.Want) ×
    (alloc.vec.Vec core.PeerState) × Std.U64 × (Option core.time.Duration) ×
    ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
    wire.Slot))) × (alloc.vec.Vec core.Action) × core.Counts ×
    (core.marker.PhantomData H))
  := do
  loop
    (fun self1 => core.Relay.admit_loop.body peer self1)
    self

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::admit]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.admit
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) :
  Result (core.Relay L H)
  := do
  let (s, t, i, i1, o, i2, a, o1, v, i3, i4, o2, v1, v2, i5, d, i6, i7, v3, v4,
    i8, o3, p, v5, c, pd) ←
    core.Relay.admit_loop self peer
  ok
    {
      settings := s,
      layout := t,
      epoch := i,
      n := i1,
      me := o,
      payload := i2,
      seed := a,
      finalized := o1,
      held := v,
      reached := i3,
      owed := i4,
      replay := o2,
      kept := v1,
      waiting := v2,
      earned := i5,
      free_at := d,
      cycle := i6,
      outer := i7,
      wants := v3,
      peers := v4,
      step := i8,
      turn := o3,
      goals := p,
      actions := v5,
      counts := c,
      hasher := pd
    }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.mark
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) (step : Std.U64) :
  Result (core.Relay L H)
  := do
  let i ← lift (UScalar.cast .Usize peer)
  let (ps, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) self.peers i
  let v := index_mut_back { ps with failed := step }
  ok { self with peers := v }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::draw]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.draw
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result ((bytes.bytes.Bytes × Std.U64) × (core.Relay L H))
  := do
  let i ← core.bump self.step
  let s ← lift (Array.to_slice self.seed)
  let a ← lift (core.num.U64.to_be_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ core.DRAW, s, s1 ]))
  let draw ← extHashInst.of s2
  let toss := Array.repeat 8#usize 0#u8
  let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut toss)
  let i1 ← wire.SALT + 8#usize
  let s4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      draw { start := wire.SALT, «end» := i1 }
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      draw { «end» := wire.SALT }
  let b ← bytes.bytes.Bytes.copy_from_slice s6
  let toss1 := to_slice_mut_back s5
  let i2 ← lift (core.num.U64.from_be_bytes toss1)
  ok ((b, i2), { self with step := i })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::reach::{impl core::ops::function::FnMut<(&'_ chain_relay::core::PeerState,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::reach::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.reach.closure.Insts.CoreOpsFunctionFnMutTupleSharedPeerStateBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.reach.closure L H) (tupled_args : core.PeerState)
  :
  Result (Bool × (core.Relay.reach.closure L H))
  := do
  let b ← core.PeerState.early tupled_args c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::reach::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::PeerState,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::reach::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.reach.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPeerStateBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.reach.closure L H) (ps : core.PeerState) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.reach.closure.Insts.CoreOpsFunctionFnMutTupleSharedPeerStateBool.call_mut
      layoutLayoutInst extHashInst c ps
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::reach::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::PeerState,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::reach::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.reach.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPeerStateBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.reach.closure L H)
  core.PeerState Bool := {
  call_once :=
    core.Relay.reach.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPeerStateBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::reach::{impl core::ops::function::FnMut<(&'_ chain_relay::core::PeerState,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::reach::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.reach.closure.Insts.CoreOpsFunctionFnMutTupleSharedPeerStateBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.reach.closure L H)
  core.PeerState Bool := {
  FnOnceInst :=
    core.Relay.reach.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPeerStateBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.reach.closure.Insts.CoreOpsFunctionFnMutTupleSharedPeerStateBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::reach]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.reach
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (view : Std.U64) :
  Result (core.Relay L H)
  := do
  if view > self.reached
  then
    let (b, early) ←
      if self.settings.replay
      then
        do
        let s := alloc.vec.Vec.deref self.peers
        let i ← core.slice.Slice.iter s
        let (early1, _) ←
          core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
            (core.Relay.reach.closure.Insts.CoreOpsFunctionFnMutTupleSharedPeerStateBool
            layoutLayoutInst extHashInst) i view
        ok (true, early1)
      else ok (false, false)
    if early
    then
      let b1 := core.option.Option.is_none self.replay
      if b1
      then
        let d ← core.SLACK
        let d1 ← core.time.Duration.saturating_add now d
        ok
          {
            self
              with
              settings := { self.settings with replay := b },
              reached := view,
              owed := view,
              replay := (some d1)
          }
      else
        ok
          {
            self
              with
              settings := { self.settings with replay := b }, reached := view
          }
    else
      ok
        {
          self
            with
            settings := { self.settings with replay := b }, reached := view
        }
  else ok self

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::stale]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.stale
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result Bool
  := do
  let len := alloc.vec.Vec.len self.kept
  if len > self.settings.keep_most
  then ok true
  else
    if len > self.settings.keep_least
    then
      let k ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept)
          self.kept 0#usize
      let d ← core.time.Duration.saturating_add k.at self.settings.keep
      core.cmp.PartialOrd.lt.trait_default
        core.time.Duration.Insts.CoreCmpPartialOrdDuration d now
    else ok false

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::expire]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.expire_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (self : core.Relay L H) :
  Result (ControlFlow (core.Relay L H) (core.Relay L H))
  := do
  let b ← core.Relay.stale layoutLayoutInst extHashInst self now
  if b
  then
    let (_, v) ← alloc.vec.Vec.remove Global self.kept 0#usize
    ok (cont { self with kept := v })
  else ok (done self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::expire]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.expire_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  loop
    (fun self1 => core.Relay.expire_loop.body layoutLayoutInst extHashInst now
      self1)
    self

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::expire]:
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.expire
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  core.Relay.expire_loop layoutLayoutInst extHashInst self now

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announce]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.announce
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (kept : core.Kept) :
  Result (core.Relay L H)
  := do
  let o ← core.Relay.share layoutLayoutInst extHashInst self
  let share ← lift (core.option.Option.unwrap_or o 0#u64)
  let i ←
    core.Kept.length
      { kept with «at» := now, taken := (alloc.vec.Vec.new Std.U32) }
  let i1 ← core.num.U64.saturating_mul share i
  let i2 ← lift (core.num.U64.saturating_add self.earned i1)
  let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone kept.announce
  let v ← alloc.vec.Vec.push self.actions (core.Action.Broadcast b)
  let i3 ← core.bump self.counts.announced
  let v1 ←
    alloc.vec.Vec.push self.kept
      { kept with «at» := now, taken := (alloc.vec.Vec.new Std.U32) }
  core.Relay.expire layoutLayoutInst extHashInst
    {
      self
        with
        kept := v1,
        earned := i2,
        actions := v,
        counts := { self.counts with announced := i3 }
    } now

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::shape]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.shape
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (frame : Slice Std.U8) :
  Result (Option layout.Shape)
  := do
  let o ← layoutLayoutInst.shape self.layout self.n frame
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global val.signers
    let fits : Bool ←
      if b
      then ok false
      else
        let i := Slice.len frame
        if val.head <= i
        then let i1 := Slice.len frame
             ok (val.tail <= i1)
        else ok false
    let i := alloc.vec.Vec.len val.signers
    let i1 ← self.n + 1#usize
    let bounded : Bool ←
      if i <= i1
      then do
           let i2 ← core.LONGEST
           ok (val.part <= i2)
      else ok false
    let bounded1 ← if fits
                   then ok bounded
                   else ok false
    core.bool.Bool.then_some bounded1 val
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      layout.Shape residual

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::arrange]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.arrange
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (message : bytes.bytes.Bytes)
  («at» : Std.Usize) :
  Result (Option (bytes.bytes.Bytes × Bool))
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s
      { start := «at» }
  let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s2
      { start := «at» }
  let o ← layoutLayoutInst.arrange self.layout self.n s3
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← core.other s1 val
    let (body, copied) ←
      match o1 with
      | none =>
        do
        let b ←
          bytes.bytes.Bytes.slice
            (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.Usize)
            message { start := «at» }
        ok (b, false)
      | some arranged =>
        do
        let b ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from arranged
        ok (b, true)
    let s4 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref body
    let o2 ← layoutLayoutInst.restore self.layout self.n s4
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let restores ←
        match val1 with
        | alloc.borrow.Cow.Borrowed restored =>
          do
          let s5 ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
          let s6 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s5
              { start := «at» }
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 restored s6
        | alloc.borrow.Cow.Owned restored =>
          do
          let s5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              Std.U8) restored ()
          let s6 ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
          let s7 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s6
              { start := «at» }
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s5 s7
      core.bool.Bool.then_some restores (body, copied)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (bytes.bytes.Bytes × Bool) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (bytes.bytes.Bytes × Bool) residual

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::cut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.cut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (subject : wire.Subject) (message : bytes.bytes.Bytes)
  (heard : alloc.vec.Vec Std.U32) :
  Result (Option core.Kept)
  := do
  let o ←
    core.Relay.arrange layoutLayoutInst extHashInst self message subject.len
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (body, copied) := val
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref body
    let o1 ← layoutLayoutInst.frame self.layout self.n s
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let frame ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from val1
      let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref frame
      let o2 ← core.Relay.shape layoutLayoutInst extHashInst self s1
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i := alloc.vec.Vec.len val2.signers
        let i1 ← i * val2.part
        let «end» ← val2.head + i1
        let i2 ← bytes.bytes.Bytes.len body
        let i3 ← «end» + val2.tail
        let rebuilds : Bool ←
          if i2 = i3
          then
            do
            let s2 ←
              bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref body
            let s3 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s2
                { «end» := val2.head }
            let s4 ←
              bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref frame
            let s5 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s4
                { «end» := val2.head }
            let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s3 s5
            if b
            then
              let s6 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref body
              let s7 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s6
                  { start := «end» }
              let s8 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref frame
              let i4 ← bytes.bytes.Bytes.len frame
              let i5 ← i4 - val2.tail
              let s9 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s8
                  { start := i5 }
              core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s7 s9
            else ok false
          else ok false
        if rebuilds
        then
          let parts ←
            bytes.bytes.Bytes.slice
              (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize)
              body { start := val2.head, «end» }
          let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref parts
          let i4 := alloc.vec.Vec.len val2.signers
          let (digests, all) ← core.digests extHashInst s2 i4 val2.part
          let s3 ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s3
              { «end» := subject.len }
          let s5 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref frame
          let s6 := alloc.vec.Vec.deref all
          let v ← core.list_digest extHashInst s4 s5 s6
          let digest ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
          let b ←
            bytes.bytes.Bytes.slice
              (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.Usize)
              message { «end» := subject.len }
          let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone digest
          let announce ← wire.Message.encode (wire.Message.Announce b frame b1)
          let i5 ← bytes.bytes.Bytes.len message
          let i6 ← if copied
                   then bytes.bytes.Bytes.len body
                   else ok 0#usize
          let i7 ← i5 + i6
          ok (some
            {
              slot := subject.slot,
              digest,
              message,
              parts,
              part := val2.part,
              held := i7,
              digests,
              announce,
              first := now,
              «at» := now,
              taken := (alloc.vec.Vec.new Std.U32),
              repeated := false,
              heard
            })
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          core.Kept residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        core.Kept residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      core.Kept residual

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure#1}<'_0, '_1, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.recall.closure_1 L H) (tupled_args : core.Kept) :
  Result (Bool × (core.Relay.recall.closure_1 L H))
  := do
  let (s, b) := c
  let b1 ←
    core.cmp.PartialEq.ne.trait_default wire.Slot.Insts.CoreCmpPartialEqSlot
      tupled_args.slot s
  if b1
  then
    let b2 ←
      core.cmp.PartialEq.ne.trait_default
        bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes tupled_args.digest b
    ok (b2, c)
  else ok (false, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure#1}<'_0, '_1, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.recall.closure_1 L H) (k : core.Kept) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
      layoutLayoutInst extHashInst c k
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure#1}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.recall.closure_1 L H)
  core.Kept Bool := {
  call_once :=
    core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure#1}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.recall.closure_1 L H)
  core.Kept Bool := {
  FnOnceInst :=
    core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.recall.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.recall.closure L H) (tupled_args : core.Kept) :
  Result (Bool × (core.Relay.recall.closure L H))
  := do
  let b ← wire.Slot.Insts.CoreCmpPartialEqSlot.eq tupled_args.slot c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.recall.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.recall.closure L H) (k : core.Kept) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.recall.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
      layoutLayoutInst extHashInst c k
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.recall.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.recall.closure L H)
  core.Kept Bool := {
  call_once :=
    core.Relay.recall.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::recall::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.recall.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.recall.closure L H)
  core.Kept Bool := {
  FnOnceInst :=
    core.Relay.recall.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.recall.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.recall
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (subject : wire.Subject) (message : bytes.bytes.Bytes)
  (heard : alloc.vec.Vec Std.U32) :
  Result ((Option core.Kept) × (core.Relay L H))
  := do
  let s := alloc.vec.Vec.deref self.kept
  let i ← core.slice.Slice.iter s
  let (o, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      (core.Relay.recall.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
      layoutLayoutInst extHashInst) i subject.slot
  match o with
  | none =>
    let o1 ←
      core.Relay.cut layoutLayoutInst extHashInst self now subject message
        heard
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let v ←
        alloc.vec.Vec.retain Global
          (core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
          layoutLayoutInst extHashInst) self.kept (val.slot, val.digest)
      ok (some val, { self with kept := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          core.Kept residual
      ok (o2, self)
  | some k =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept)
        self.kept k
    let b ← bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq k1.message message
    if b
    then
      let (kept, v) ← alloc.vec.Vec.remove Global self.kept k
      ok (some { kept with repeated := true }, { self with kept := v })
    else
      let o1 ←
        core.Relay.cut layoutLayoutInst extHashInst self now subject message
          heard
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ←
          alloc.vec.Vec.retain Global
            (core.Relay.recall.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
            layoutLayoutInst extHashInst) self.kept (val.slot, val.digest)
        ok (some val, { self with kept := v })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o2 ←
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            core.Kept residual
        ok (o2, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Want,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure#1}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWantBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.mark_held.closure_1 L H)
  (tupled_args : core.Want) :
  Result (Bool × (core.Relay.mark_held.closure_1 L H))
  := do
  let b ← wire.Slot.covers c tupled_args.slot
  ok (¬ b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Want,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure#1}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWantBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.mark_held.closure_1 L H) (w : core.Want) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWantBool.call_mut
      layoutLayoutInst extHashInst c w
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Want,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWantBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.mark_held.closure_1 L H)
  core.Want Bool := {
  call_once :=
    core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWantBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Want,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWantBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.mark_held.closure_1 L H)
  core.Want Bool := {
  FnOnceInst :=
    core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWantBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWantBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.mark_held.closure L H) (tupled_args : wire.Slot)
  :
  Result (Bool × (core.Relay.mark_held.closure L H))
  := do
  ok (decide (tupled_args.view > c), c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.mark_held.closure L H) (s : wire.Slot) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
      layoutLayoutInst extHashInst c s
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.mark_held.closure L H)
  wire.Slot Bool := {
  call_once :=
    core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::mark_held::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.mark_held.closure L H)
  wire.Slot Bool := {
  FnOnceInst :=
    core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.mark_held_loop.body
  (i : Std.U64) (k : wire.Kind) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec core.PeerState) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    core.PeerState)) (alloc.vec.Vec core.PeerState))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i1 =>
    let (ps, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v i1
    let ps1 ← core.PeerState.forget ps { view := i, kind := k }
    let v1 := index_mut_back ps1
    ok (cont (iter1, v1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.mark_held_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.PeerState)
  (i : Std.U64) (k : wire.Kind) :
  Result (alloc.vec.Vec core.PeerState)
  := do
  loop
    (fun (iter1, v1) => core.Relay.mark_held_loop.body i k iter1 v1)
    (iter, v)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.mark_held
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) :
  Result ((alloc.vec.Vec Std.U32) × (core.Relay L H))
  := do
  let o ← core.Relay.wanted layoutLayoutInst extHashInst self slot
  let (self1, heard) ←
    match o with
    | none => ok (self, alloc.vec.Vec.new Std.U32)
    | some w =>
      do
      let w1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self.wants w
      let heard1 ← core.Want.announcers w1
      ok (self, heard1)
  let (o1, slot1, higher) ←
    match self1.finalized with
    | none => ok (none, slot, true)
    | some view => ok (self1.finalized, slot, view < slot.view)
  let b ← wire.Kind.Insts.CoreCmpPartialEqKind.eq slot1.kind wire.Kind.Finalize
  let (o2, v) ←
    if b
    then
      if higher
      then
        do
        let v1 ←
          alloc.vec.Vec.retain Global
            (core.Relay.mark_held.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool
            layoutLayoutInst extHashInst) self1.held slot1.view
        ok (some slot1.view, v1)
      else
        do
        let b1 ←
          core.Relay.holds layoutLayoutInst extHashInst
            { self1 with finalized := o1 } slot1
        let v1 ←
          if b1
          then ok self1.held
          else
            do
            let v2 ← core.add_slot self1.held slot1
            let i := alloc.vec.Vec.len v2
            if i > core.HELD
            then let (_, v3) ← alloc.vec.Vec.remove Global v2 0#usize
                 ok v3
            else ok v2
        ok (o1, v1)
    else
      do
      let b1 ←
        core.Relay.holds layoutLayoutInst extHashInst
          { self1 with finalized := o1 } slot1
      let v1 ←
        if b1
        then ok self1.held
        else
          do
          let v2 ← core.add_slot self1.held slot1
          let i := alloc.vec.Vec.len v2
          if i > core.HELD
          then let (_, v3) ← alloc.vec.Vec.remove Global v2 0#usize
               ok v3
          else ok v2
      ok (o1, v1)
  let v1 ←
    alloc.vec.Vec.retain Global
      (core.Relay.mark_held.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWantBool
      layoutLayoutInst extHashInst) self1.wants slot1
  let i := alloc.vec.Vec.len self1.peers
  let v2 ←
    core.Relay.mark_held_loop { start := 0#usize, «end» := i } self1.peers
      slot1.view slot1.kind
  ok (heard,
    { self1 with finalized := o2, held := v, wants := v1, peers := v2 })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure#1}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.thank.closure_1 L H) (tupled_args : core.Offer) :
  Result (Bool × (core.Relay.thank.closure_1 L H))
  := do
  let b ←
    core.option.Option.Insts.CoreCmpPartialEqOption.eq (core.cmp.PartialEqVec
      core.cmp.PartialEqU8) tupled_args.answer c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure#1}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.thank.closure_1 L H) (o : core.Offer) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      layoutLayoutInst extHashInst c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.thank.closure_1 L H)
  core.Offer Bool := {
  call_once :=
    core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.thank.closure_1 L H)
  core.Offer Bool := {
  FnOnceInst :=
    core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure}<L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.thank.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.thank.closure L H) (tupled_args : core.Offer) :
  Result (Bool × (core.Relay.thank.closure L H))
  := do
  let b := core.option.Option.is_some tupled_args.answer
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure}<L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.thank.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.thank.closure L H) (o : core.Offer) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.thank.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      layoutLayoutInst extHashInst c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure}<L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.thank.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.thank.closure L H)
  core.Offer Bool := {
  call_once :=
    core.Relay.thank.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::thank::{closure}<L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.thank.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.thank.closure L H)
  core.Offer Bool := {
  FnOnceInst :=
    core.Relay.thank.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.thank.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.thank
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot)
  (message : Slice Std.U8) :
  Result (core.Relay L H)
  := do
  let o ← core.Relay.wanted layoutLayoutInst extHashInst self slot
  match o with
  | none => ok self
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let s := alloc.vec.Vec.deref w1.offers
    let i ← core.slice.Slice.iter s
    let (b, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        (core.Relay.thank.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
        layoutLayoutInst extHashInst) i ()
    if b
    then
      let v ← core.message_digest extHashInst message
      let w2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self.wants w
      let s1 := alloc.vec.Vec.deref w2.offers
      let i1 ← core.slice.Slice.iter s1
      let (o1, _) ←
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
          (core.Relay.thank.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
          layoutLayoutInst extHashInst) i1 (some v)
      match o1 with
      | none => ok self
      | some k =>
        let w3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
            self.wants w
        let o2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            core.Offer) w3.offers k
        core.Relay.mark layoutLayoutInst extHashInst self o2.peer 0#u64
    else ok self

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::passed]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.passed
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) :
  Result Bool
  := do
  match self.finalized with
  | none => ok false
  | some top =>
    if top > slot.view
    then ok true
    else
      if top = slot.view
      then
        core.cmp.PartialEq.ne.trait_default
          wire.Kind.Insts.CoreCmpPartialEqKind slot.kind wire.Kind.Finalize
      else ok false

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::broadcast]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.broadcast
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (message : bytes.bytes.Bytes) :
  Result (Bool × (core.Relay L H))
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
  let o ← wire.read_subject s self.payload
  match o with
  | none => ok (false, self)
  | some subject =>
    if subject.epoch != self.epoch
    then ok (false, self)
    else
      let b ← core.Relay.passed layoutLayoutInst extHashInst self subject.slot
      if b
      then ok (true, self)
      else
        let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
        let self1 ←
          core.Relay.thank layoutLayoutInst extHashInst self subject.slot s1
        let (heard, self2) ←
          core.Relay.mark_held layoutLayoutInst extHashInst self1 subject.slot
        let b1 ←
          core.cmp.PartialEq.ne.trait_default
            wire.Kind.Insts.CoreCmpPartialEqKind subject.slot.kind
            wire.Kind.Notarize
        let self3 ←
          if b1
          then
            core.Relay.reach layoutLayoutInst extHashInst self2 now
              subject.slot.view
          else ok self2
        let b2 := core.option.Option.is_none self3.me
        if b2
        then ok (true, self3)
        else
          let (o1, self4) ←
            core.Relay.recall layoutLayoutInst extHashInst self3 now subject
              message heard
          match o1 with
          | none =>
            let i ← core.bump self4.counts.whole
            ok (false,
              { self4 with counts := { self4.counts with whole := i } })
          | some kept =>
            let self5 ←
              core.Relay.announce layoutLayoutInst extHashInst self4 now kept
            ok (true, self5)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::remember::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::remember::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.remember.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.remember.closure L H) (tupled_args : core.Vote) :
  Result (Bool × (core.Relay.remember.closure L H))
  := do
  let b ←
    core.cmp.PartialOrd.le.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration tupled_args.pinned c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::remember::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::remember::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.remember.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.remember.closure L H) (v : core.Vote) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.remember.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
      layoutLayoutInst extHashInst c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::remember::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::remember::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.remember.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.remember.closure L H)
  core.Vote Bool := {
  call_once :=
    core.Relay.remember.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::remember::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::remember::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.remember.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.remember.closure L H)
  core.Vote Bool := {
  FnOnceInst :=
    core.Relay.remember.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.remember.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::remember]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.remember
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (vote : core.Vote) :
  Result (core.Relay L H)
  := do
  let i ← lift (UScalar.cast .Usize sender)
  let (ps, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) self.peers i
  let votes ← alloc.vec.Vec.push ps.votes vote
  let i1 := alloc.vec.Vec.len votes
  if i1 > self.settings.votes
  then
    let s := alloc.vec.Vec.deref votes
    let i2 ← core.slice.Slice.iter s
    let (o, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
        (core.Relay.remember.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
        layoutLayoutInst extHashInst) i2 now
    match o with
    | none =>
      let v := index_mut_back { ps with votes }
      ok { self with peers := v }
    | some oldest =>
      let (_, votes1) ← alloc.vec.Vec.remove Global votes oldest
      let v := index_mut_back { ps with votes := votes1 }
      ok { self with peers := v }
  else let v := index_mut_back { ps with votes }
       ok { self with peers := v }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::read_vote]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.read_vote
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (vote : Slice Std.U8) :
  Result (core.Relay L H)
  := do
  let o ← wire.read_subject vote self.payload
  match o with
  | none => ok self
  | some subject =>
    let o1 ← wire.read_varint vote subject.len
    match o1 with
    | none => ok self
    | some p =>
      let (signer, «at») := p
      if subject.epoch != self.epoch
      then ok self
      else
        let i ← lift (core.convert.num.FromU64U32.from sender)
        if signer != i
        then ok self
        else
          let i1 ← lift (UScalar.cast .Usize sender)
          if i1 >= self.n
          then ok self
          else
            let i2 ← lift (UScalar.cast .Usize sender)
            let ps ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                core.PeerState) self.peers i2
            if ps.blocked
            then ok self
            else
              let b ←
                core.option.Option.Insts.CoreCmpPartialEqOption.eq
                  core.cmp.PartialEqU32 (some sender) self.me
              let (self1, s) ←
                if b
                then
                  do
                  let self2 ←
                    core.Relay.reach layoutLayoutInst extHashInst self now
                      subject.slot.view
                  ok (self2, subject.slot)
                else ok (self, subject.slot)
              let b1 ← core.Relay.holds layoutLayoutInst extHashInst self1 s
              if b1
              then ok self1
              else
                let i3 ← lift (UScalar.cast .Usize sender)
                let ps1 ←
                  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                    core.PeerState) self1.peers i3
                let s1 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) vote
                    { «end» := subject.len }
                let o2 ← core.PeerState.voted ps1 s1
                let b2 := core.option.Option.is_some o2
                if b2
                then ok self1
                else
                  let message ← bytes.bytes.Bytes.copy_from_slice vote
                  let s2 ←
                    bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref
                      message
                  let s3 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                      s2 { start := «at» }
                  let o3 ← layoutLayoutInst.part self1.layout s3
                  match o3 with
                  | none => ok self1
                  | some part =>
                    let b3 ←
                      bytes.bytes.Bytes.slice
                        (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds
                        Std.Usize) message { «end» := subject.len }
                    let b4 ← ext.within message part
                    let (s4, b5) ←
                      if self1.reached = 0#u64
                      then ok (s, true)
                      else
                        do
                        let i4 ←
                          lift (core.num.U64.saturating_add self1.reached
                            1#u64)
                        ok (s, decide (s.view > i4))
                    let d ← core.time.Duration.ZERO
                    core.Relay.remember layoutLayoutInst extHashInst self1 now
                      sender
                      {
                        slot := s4,
                        message,
                        subject := b3,
                        part := b4,
                        digest := none,
                        early := b5,
                        pinned := d
                      }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::vote]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.vote
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (vote : Slice Std.U8) :
  Result (core.Relay L H)
  := do
  let i ← lift (UScalar.cast .Usize sender)
  let (s, v) ←
    if i < self.n
    then
      do
      let d ← core.time.Duration.saturating_add now self.settings.timeout
      let i1 ← lift (UScalar.cast .Usize sender)
      let (ps, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.PeerState) self.peers i1
      let v1 := index_mut_back { ps with heard := d }
      ok (self.settings, v1)
    else ok (self.settings, self.peers)
  core.Relay.read_vote layoutLayoutInst extHashInst
    { self with settings := s, peers := v } now sender vote

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::replay_of]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.replay_of_loop.body
  (i : Std.U64) (i1 : Std.U64) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.PeerState)
  (v1 : alloc.vec.Vec core.Action) (c : core.Counts) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    core.PeerState) × (alloc.vec.Vec core.Action) × core.Counts)
    ((alloc.vec.Vec core.PeerState) × (alloc.vec.Vec core.Action) ×
    core.Counts))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, c))
  | some k =>
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v i2
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Vote)
        ps.votes k
    let ps1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v i2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Vote)
        ps1.votes k
    if v3.early
    then
      if i1 <= v2.slot.view
      then
        let i3 ← lift (core.num.U64.saturating_add i 1#u64)
        if v2.slot.view <= i3
        then
          let (ps2, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              core.PeerState) v i2
          let (v4, index_mut_back1) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              core.Vote) ps2.votes k
          let i4 ← core.bump c.replayed
          let i5 ← lift (UScalar.cast .U32 i2)
          let v5 := index_mut_back1 { v4 with early := false }
          let v6 := index_mut_back { ps2 with votes := v5 }
          let ps3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.PeerState) v6 i2
          let v7 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.Vote) ps3.votes k
          let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone v7.message
          let v8 ← alloc.vec.Vec.push v1 (core.Action.Replay i5 b)
          ok (cont (iter1, v6, v8, { c with replayed := i4 }))
        else ok (cont (iter1, v, v1, c))
      else ok (cont (iter1, v, v1, c))
    else ok (cont (iter1, v, v1, c))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::replay_of]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.replay_of_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64) (i1 : Std.U64)
  (v : alloc.vec.Vec core.PeerState) (v1 : alloc.vec.Vec core.Action)
  (c : core.Counts) (i2 : Std.Usize) :
  Result ((alloc.vec.Vec core.PeerState) × (alloc.vec.Vec core.Action) ×
    core.Counts)
  := do
  loop
    (fun (iter1, v2, v3, c1) => core.Relay.replay_of_loop.body i i1 i2 iter1 v2
      v3 c1)
    (iter, v, v1, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::replay_of]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.replay_of
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (i : Std.Usize) :
  Result (core.Relay L H)
  := do
  let ps ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self.peers i
  let i1 := alloc.vec.Vec.len ps.votes
  let (v, v1, c) ←
    core.Relay.replay_of_loop { start := 0#usize, «end» := i1 } self.reached
      self.owed self.peers self.actions self.counts i
  ok { self with peers := v, actions := v1, counts := c }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::replay]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.impl.replay_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) self.peers i
    if ps.blocked
    then ok (cont (iter1, self))
    else
      let self1 ← core.Relay.replay_of layoutLayoutInst extHashInst self i
      ok (cont (iter1, self1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::replay]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.impl.replay_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.impl.replay_loop.body layoutLayoutInst
      extHashInst iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::replay]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.impl.replay
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result (core.Relay L H)
  := do
  let i := alloc.vec.Vec.len self.peers
  core.Relay.impl.replay_loop layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } { self with replay := none }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::unplayed::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::unplayed::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.unplayed.closure L H) (tupled_args : core.Vote) :
  Result (Bool × (core.Relay.unplayed.closure L H))
  := do
  let b ←
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq tupled_args.message c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::unplayed::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::unplayed::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.unplayed.closure L H) (v : core.Vote) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
      layoutLayoutInst extHashInst c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::unplayed::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::unplayed::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.unplayed.closure L H)
  core.Vote Bool := {
  call_once :=
    core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::unplayed::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::unplayed::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.unplayed.closure L H)
  core.Vote Bool := {
  FnOnceInst :=
    core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::unplayed]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.unplayed
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (signer : Std.U32) (message : bytes.bytes.Bytes) :
  Result (core.Relay L H)
  := do
  let i ← lift (UScalar.cast .Usize signer)
  let i1 := alloc.vec.Vec.len self.peers
  if i < i1
  then
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) self.peers i
    let s := alloc.vec.Vec.deref ps.votes
    let i2 ← core.slice.Slice.iter s
    let (o, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
        (core.Relay.unplayed.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
        layoutLayoutInst extHashInst) i2 message
    match o with
    | none => ok self
    | some k =>
      let (ps1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.PeerState) self.peers i
      let (v, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Vote) ps1.votes k
      let i3 ← lift (core.num.U64.saturating_sub self.counts.replayed 1#u64)
      let b := core.option.Option.is_none self.replay
      if b
      then
        let d ← core.SLACK
        let d1 ← core.time.Duration.saturating_add now d
        let v1 := index_mut_back1 { v with early := true }
        let v2 := index_mut_back { ps1 with votes := v1 }
        ok
          {
            self
              with
              replay := (some d1),
              peers := v2,
              counts := { self.counts with replayed := i3 }
          }
      else
        let v1 := index_mut_back1 { v with early := true }
        let v2 := index_mut_back { ps1 with votes := v1 }
        ok
          {
            self
              with
              peers := v2, counts := { self.counts with replayed := i3 }
          }
  else ok self

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::deliver]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.deliver
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (message : bytes.bytes.Bytes) :
  Result (core.Relay L H)
  := do
  let self1 ← core.Relay.admit layoutLayoutInst extHashInst self sender
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
  let o ← wire.read_subject s self1.payload
  let self2 ←
    match o with
    | none => ok self1
    | some subject =>
      if subject.epoch = self1.epoch
      then
        do
        let i ← lift (UScalar.cast .Usize sender)
        let ps ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            core.PeerState) self1.peers i
        if ps.blocked
        then ok self1
        else
          let i1 ← lift (UScalar.cast .Usize sender)
          if i1 < self1.n
          then
            let o1 ←
              core.Relay.wanted layoutLayoutInst extHashInst self1 subject.slot
            match o1 with
            | none => ok self1
            | some w =>
              let «until» ←
                core.time.Duration.saturating_add now self1.settings.timeout
              let (w1, index_mut_back) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  core.Want) self1.wants w
              let (b, v) ← core.add w1.gave sender
              if b
              then
                let v1 := index_mut_back { w1 with gave := v }
                let (w2, index_mut_back1) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice core.Want) v1 w
                let v2 ← alloc.vec.Vec.push w2.given (sender, «until»)
                let v3 := index_mut_back1 { w2 with given := v2 }
                let (w3, index_mut_back2) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice core.Want) v3 w
                let v4 := index_mut_back2 { w3 with due := (some «until») }
                ok { self1 with wants := v4 }
              else
                let v1 := index_mut_back { w1 with gave := v }
                let i2 ←
                  core.cmp.Ord.max.trait_default core.cmp.OrdU64 self1.step 1#u64
                core.Relay.mark layoutLayoutInst extHashInst
                  { self1 with wants := v1 } sender i2
          else ok self1
      else ok self1
  let v ← alloc.vec.Vec.push self2.actions (core.Action.Deliver sender message)
  ok { self2 with actions := v }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::failed::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::failed::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.failed.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.failed.closure L H) (tupled_args : core.Offer) :
  Result (Bool × (core.Relay.failed.closure L H))
  := do
  let b ← core.Offer.open_since tupled_args c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::failed::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::failed::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.failed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.failed.closure L H) (o : core.Offer) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.failed.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      layoutLayoutInst extHashInst c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::failed::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::failed::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.failed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.failed.closure L H)
  core.Offer Bool := {
  call_once :=
    core.Relay.failed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::failed::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::failed::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.failed.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.failed.closure L H)
  core.Offer Bool := {
  FnOnceInst :=
    core.Relay.failed.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.failed.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in::{impl core::ops::function::Fn<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::open_in::{closure}<'_0, '_1, L, H>}::call]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.open_in.closure.Insts.CoreOpsFunctionFnTupleSharedOfferBool.call
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.open_in.closure L H) (tupled_args : core.Offer) :
  Result Bool
  := do
  let (i, s) := c
  if tupled_args.peer = i
  then
    let b := core.option.Option.is_some tupled_args.open
    if b
    then core.same tupled_args.digest s
    else ok false
  else ok false

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::open_in::{closure}<'_0, '_1, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.open_in.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (state : core.Relay.open_in.closure L H) (args : core.Offer) :
  Result (Bool × (core.Relay.open_in.closure L H))
  := do
  let b ←
    core.Relay.open_in.closure.Insts.CoreOpsFunctionFnTupleSharedOfferBool.call
      layoutLayoutInst extHashInst state args
  ok (b, state)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::open_in::{closure}<'_0, '_1, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.open_in.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.open_in.closure L H) (o : core.Offer) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.open_in.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      layoutLayoutInst extHashInst c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::open_in::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.open_in.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.open_in.closure L H)
  core.Offer Bool := {
  call_once :=
    core.Relay.open_in.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::open_in::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.open_in.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.open_in.closure L H)
  core.Offer Bool := {
  FnOnceInst :=
    core.Relay.open_in.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.open_in.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.open_in
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) (peer : Std.U32)
  (digest : Slice Std.U8) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let o ← core.Relay.wanted layoutLayoutInst extHashInst self slot
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants val
    let s := alloc.vec.Vec.deref w.offers
    let i ← core.slice.Slice.iter s
    let (o1, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
        (core.Relay.open_in.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
        layoutLayoutInst extHashInst) i (peer, digest)
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 => ok (some (val, val1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.Usize × Std.Usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.Usize × Std.Usize) residual

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_ask]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.open_ask_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (s : core.Settings) (t : L) (i : Std.U64) (i1 : Std.Usize)
  (o : Option Std.U32) (i2 : Std.Usize) (a : Array Std.U8 32#usize)
  (o1 : Option Std.U64) (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64)
  (i4 : Std.U64) (o2 : Option core.time.Duration)
  (v1 : alloc.vec.Vec core.Kept) (v2 : alloc.vec.Vec core.Waiting)
  (i5 : Std.U64) (d : core.time.Duration) (i6 : Std.U64) (i7 : Std.U64)
  (v3 : alloc.vec.Vec core.Want) (v4 : alloc.vec.Vec core.PeerState)
  (i8 : Std.U64) (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (peer : Std.U32) (digest : Slice Std.U8)
  (announced : alloc.vec.Vec wire.Slot) (iter : core.ops.range.Range Std.Usize)
  (found : Option (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Std.Usize ×
    Std.Usize))) (Option (Std.Usize × Std.Usize)))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done found)
  | some j =>
    let b := core.option.Option.is_none found
    if b
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Slot)
          announced j
      let found1 ←
        core.Relay.open_in layoutLayoutInst extHashInst
          {
            settings := s,
            layout := t,
            epoch := i,
            n := i1,
            me := o,
            payload := i2,
            seed := a,
            finalized := o1,
            held := v,
            reached := i3,
            owed := i4,
            replay := o2,
            kept := v1,
            waiting := v2,
            earned := i5,
            free_at := d,
            cycle := i6,
            outer := i7,
            wants := v3,
            peers := v4,
            step := i8,
            turn := o3,
            goals := p,
            actions := v5,
            counts := c,
            hasher := pd
          } s1 peer digest
      ok (cont (iter1, found1))
    else ok (cont (iter1, found))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_ask]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.open_ask_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (s : core.Settings)
  (t : L) (i : Std.U64) (i1 : Std.Usize) (o : Option Std.U32) (i2 : Std.Usize)
  (a : Array Std.U8 32#usize) (o1 : Option Std.U64)
  (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64) (i4 : Std.U64)
  (o2 : Option core.time.Duration) (v1 : alloc.vec.Vec core.Kept)
  (v2 : alloc.vec.Vec core.Waiting) (i5 : Std.U64) (d : core.time.Duration)
  (i6 : Std.U64) (i7 : Std.U64) (v3 : alloc.vec.Vec core.Want)
  (v4 : alloc.vec.Vec core.PeerState) (i8 : Std.U64)
  (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (peer : Std.U32) (digest : Slice Std.U8)
  (announced : alloc.vec.Vec wire.Slot)
  (found : Option (Std.Usize × Std.Usize)) :
  Result (Option (Std.Usize × Std.Usize))
  := do
  loop
    (fun (iter1, found1) => core.Relay.open_ask_loop.body layoutLayoutInst
      extHashInst s t i i1 o i2 a o1 v i3 i4 o2 v1 v2 i5 d i6 i7 v3 v4 i8 o3 p
      v5 c pd peer digest announced iter1 found1)
    (iter, found)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_ask]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.open_ask
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) (digest : Slice Std.U8)
  :
  Result (Option (Std.Usize × Std.Usize))
  := do
  let s := alloc.vec.Vec.deref self.peers
  let i ← lift (UScalar.cast .Usize peer)
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      s i
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := alloc.vec.Vec.len val.announced
    core.Relay.open_ask_loop layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i1 } self.settings self.layout self.epoch
      self.n self.me self.payload self.seed self.finalized self.held
      self.reached self.owed self.replay self.kept self.waiting self.earned
      self.free_at self.cycle self.outer self.wants self.peers self.step
      self.turn self.goals self.actions self.counts self.hasher peer digest
      val.announced none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.Usize × Std.Usize) residual

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::failed]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.failed
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (digest : Slice Std.U8) :
  Result (Bool × (core.Relay L H))
  := do
  let o ← core.Relay.open_ask layoutLayoutInst extHashInst self sender digest
  match o with
  | none => ok (true, self)
  | some p =>
    let (w, k) := p
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        w1.offers k
    let (w2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let (o2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        core.Offer) w2.offers k
    let v := index_mut_back1 { o2 with «open» := none }
    let v1 := index_mut_back { w2 with offers := v }
    let (w3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
        v1 w
    let (o3, index_mut_back3) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        core.Offer) w3.offers k
    if o1.running
    then
      let v2 := index_mut_back3 { o3 with running := false }
      let v3 := index_mut_back2 { w3 with offers := v2 }
      let self1 ←
        core.Relay.mark layoutLayoutInst extHashInst { self with wants := v3 }
          sender self.step
      let w4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self1.wants w
      let w5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self1.wants w
      let s := alloc.vec.Vec.deref w5.offers
      let i ← core.slice.Slice.iter s
      let («open», _) ←
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
          (core.Relay.failed.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
          layoutLayoutInst extHashInst) i w4.began
      let w6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self1.wants w
      let b ← alloc.vec.Vec.is_empty Global w6.given
      if b
      then
        if «open»
        then ok (true, self1)
        else
          let (w7, index_mut_back4) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              core.Want) self1.wants w
          let v4 := index_mut_back4 { w7 with due := (some now) }
          ok (true, { self1 with wants := v4 })
      else ok (true, self1)
    else
      let v2 := index_mut_back3 { o3 with running := false }
      let v3 := index_mut_back2 { w3 with offers := v2 }
      ok (true, { self with wants := v3 })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::part]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.part
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (subject : Slice Std.U8)
  (signer : Std.U32) :
  Result ((Option (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) × (core.Relay L
    H))
  := do
  let i ← lift (UScalar.cast .Usize signer)
  let i1 := alloc.vec.Vec.len self.peers
  if i >= i1
  then ok (none, self)
  else
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) self.peers i
    let o ← core.PeerState.voted ps subject
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ps1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.PeerState) self.peers i
      let (vote, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Vote) ps1.votes val
      let digest ←
        match vote.digest with
        | none =>
          do
          let s ←
            bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref vote.part
          core.part_digest extHashInst s
        | some digest1 => alloc.vec.CloneVec.clone core.clone.CloneU8 digest1
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 digest
      let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone vote.part
      let v1 := index_mut_back1 { vote with digest := (some v) }
      let v2 := index_mut_back { ps1 with votes := v1 }
      ok (some (b, digest), { self with peers := v2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o1 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)) residual
      ok (o1, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::gather]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.gather_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (subject : Slice Std.U8) (signers : Slice Std.U32)
  (len : Std.Usize) (bits : Slice Bool) (sent : bytes.bytes.Bytes)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (parts : alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)))
  («at» : Std.Usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H) ×
    (alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) × Std.Usize ×
    Bool) ((core.Relay L H) × (alloc.vec.Vec (bytes.bytes.Bytes ×
    (alloc.vec.Vec Std.U8))) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parts, whole))
  | some j =>
    if whole
    then
      let b ← Slice.index_usize bits j
      if b
      then
        let i ← «at» + len
        let part ←
          bytes.bytes.Bytes.slice
            (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) sent
            { start := «at», «end» := i }
        let at1 ← «at» + len
        let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref part
        let digest ← core.part_digest extHashInst s
        let parts1 ← alloc.vec.Vec.push parts (part, digest)
        ok (cont (iter1, self, parts1, at1, true))
      else
        let i ← Slice.index_usize signers j
        let (o1, self1) ←
          core.Relay.part layoutLayoutInst extHashInst self subject i
        match o1 with
        | none => ok (cont (iter1, self1, parts, «at», false))
        | some part =>
          let parts1 ← alloc.vec.Vec.push parts part
          ok (cont (iter1, self1, parts1, «at», true))
    else ok (cont (iter1, self, parts, «at», false))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::gather]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.gather_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (subject : Slice Std.U8) (signers : Slice Std.U32) (len : Std.Usize)
  (bits : Slice Bool) (sent : bytes.bytes.Bytes)
  (parts : alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)))
  («at» : Std.Usize) (whole : Bool) :
  Result ((core.Relay L H) × (alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec
    Std.U8))) × Bool)
  := do
  loop
    (fun (iter1, self1, parts1, at1, whole1) => core.Relay.gather_loop.body
      layoutLayoutInst extHashInst subject signers len bits sent iter1 self1
      parts1 at1 whole1)
    (iter, self, parts, «at», whole)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::gather]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.gather
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (subject : Slice Std.U8)
  (signers : Slice Std.U32) (len : Std.Usize) (bits : Slice Bool)
  (sent : bytes.bytes.Bytes) :
  Result ((Option (alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))))
    × (core.Relay L H))
  := do
  let i := Slice.len signers
  let parts :=
    alloc.vec.Vec.with_capacity (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)) i
  let i1 := Slice.len signers
  let «at» ← core.num.Usize.div_ceil i1 8#usize
  let i2 := Slice.len signers
  let (self1, parts1, whole) ←
    core.Relay.gather_loop layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i2 } self subject signers len bits sent
      parts «at» true
  let o ← core.bool.Bool.then_some whole parts1
  ok (o, self1)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::filled]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.filled
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (digest : Slice Std.U8) (sent : bytes.bytes.Bytes) :
  Result (Bool × (core.Relay L H))
  := do
  let o ← core.Relay.open_ask layoutLayoutInst extHashInst self sender digest
  match o with
  | none => ok (true, self)
  | some p =>
    let (w, k) := p
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let offer ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        w1.offers k
    let subject ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone offer.subject
    let signers ←
      alloc.vec.CloneVec.clone core.clone.CloneU32 offer.shape.signers
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref sent
    let i := alloc.vec.Vec.len signers
    let o1 ← wire.read_bits s i
    match o1 with
    | none =>
      let (_, self1) ←
        core.Relay.failed layoutLayoutInst extHashInst self now sender digest
      ok (false, self1)
    | some bits =>
      let i1 ← bytes.bytes.Bytes.len sent
      let i2 := alloc.vec.Vec.len signers
      let i3 ← core.num.Usize.div_ceil i2 8#usize
      let s1 := alloc.vec.Vec.deref bits
      let i4 ← core.ones s1
      let i5 ← i4 * offer.shape.part
      let i6 ← i3 + i5
      if i1 = i6
      then
        let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref subject
        let s3 := alloc.vec.Vec.deref signers
        let s4 := alloc.vec.Vec.deref bits
        let (o2, self1) ←
          core.Relay.gather layoutLayoutInst extHashInst self s2 s3
            offer.shape.part s4 sent
        match o2 with
        | none =>
          core.Relay.failed layoutLayoutInst extHashInst self1 now sender
            digest
        | some parts =>
          let w2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.Want) self1.wants w
          let o3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.Offer) w2.offers k
          let s5 := alloc.vec.Vec.deref parts
          let o4 ←
            core.join layoutLayoutInst extHashInst self1.layout self1.n o3 s5
          match o4 with
          | none =>
            let (_, self2) ←
              core.Relay.failed layoutLayoutInst extHashInst self1 now sender
                digest
            ok (false, self2)
          | some message =>
            let (w3, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                core.Want) self1.wants w
            let (offer1, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                core.Offer) w3.offers k
            let s6 ←
              bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref message
            let v ← core.message_digest extHashInst s6
            let i7 ← core.bump self1.counts.pulled
            let v1 :=
              index_mut_back1
                {
                  offer1
                    with
                    «open» := none, running := false, answer := (some v)
                }
            let v2 := index_mut_back { w3 with offers := v1 }
            let self2 ←
              core.Relay.deliver layoutLayoutInst extHashInst
                {
                  self1
                    with
                    wants := v2, counts := { self1.counts with pulled := i7 }
                } now sender message
            ok (true, self2)
      else
        let (_, self1) ←
          core.Relay.failed layoutLayoutInst extHashInst self now sender digest
        ok (false, self1)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::refuse]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.refuse
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32)
  (digest : bytes.bytes.Bytes) :
  Result (core.Relay L H)
  := do
  let b ← wire.Message.encode (wire.Message.Refuse digest)
  let v ← alloc.vec.Vec.push self.actions (core.Action.Send peer b)
  let i ← core.bump self.counts.refused
  ok { self with actions := v, counts := { self.counts with refused := i } }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::lowest]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.lowest_loop.body
  (v : alloc.vec.Vec core.Waiting) (peer : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (oldest : Option Std.Usize)
  (best : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize) ×
    (Option Std.Usize)) ((Option Std.Usize) × (Option Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (oldest, best))
  | some i =>
    let lower : Bool ←
      match best with
      | none => ok true
      | some j =>
        do
        let w ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            core.Waiting) v i
        let w1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            core.Waiting) v j
        wire.Slot.below w.slot w1.slot
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Waiting)
        v i
    if w.peer = peer
    then
      let b := core.option.Option.is_none oldest
      if b
      then ok (cont (iter1, o, best))
      else
        if lower
        then ok (cont (iter1, oldest, o))
        else ok (cont (iter1, oldest, best))
    else ok (cont (iter1, oldest, best))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::lowest]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.lowest_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Waiting)
  (peer : Std.U32) (oldest : Option Std.Usize) (best : Option Std.Usize) :
  Result ((Option Std.Usize) × (Option Std.Usize))
  := do
  loop
    (fun (iter1, oldest1, best1) => core.Relay.lowest_loop.body v peer iter1
      oldest1 best1)
    (iter, oldest, best)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::lowest]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.lowest
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.waiting
  let (best, best1) ←
    core.Relay.lowest_loop { start := 0#usize, «end» := i } self.waiting peer
      none none
  let b := core.option.Option.is_some best1
  if b
  then ok best1
  else ok best

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::drained::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::drained::{closure}<'_0, '_1, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.drained.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.drained.closure L H) (tupled_args : core.Waiting)
  :
  Result (Bool × (core.Relay.drained.closure L H))
  := do
  let (d, i) := c
  let b ←
    core.cmp.PartialOrd.le.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration tupled_args.ready d
  if b
  then let i1 ← lift (UScalar.cast .Usize tupled_args.peer)
       ok (decide (i1 < i), c)
  else ok (false, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::drained::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::drained::{closure}<'_0, '_1, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.drained.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.drained.closure L H) (w : core.Waiting) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.drained.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
      layoutLayoutInst extHashInst c w
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::drained::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::drained::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.drained.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.drained.closure L H)
  core.Waiting Bool := {
  call_once :=
    core.Relay.drained.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::drained::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::drained::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.drained.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.drained.closure L H)
  core.Waiting Bool := {
  FnOnceInst :=
    core.Relay.drained.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.drained.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::drained]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.drained
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  let s := alloc.vec.Vec.deref self.waiting
  let i ← core.slice.Slice.iter s
  let (b, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      (core.Relay.drained.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
      layoutLayoutInst extHashInst) i (now, self.n)
  if b
  then ok self
  else let i1 ← core.bump self.cycle
       ok { self with cycle := i1 }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::turn_away]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.turn_away
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (i : Std.Usize) :
  Result (core.Relay L H)
  := do
  let (w, v) ← alloc.vec.Vec.remove Global self.waiting i
  let self1 ←
    core.Relay.drained layoutLayoutInst extHashInst { self with waiting := v }
      now
  core.Relay.refuse layoutLayoutInst extHashInst self1 w.peer w.digest

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnMut<(&'_ &'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#2}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedSharedWaitingBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.asked.closure_2 L H) (tupled_args : core.Waiting)
  :
  Result (Bool × (core.Relay.asked.closure_2 L H))
  := do
  ok (decide (tupled_args.peer = c), c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnOnce<(&'_ &'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#2}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedSharedWaitingBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.asked.closure_2 L H) (w : core.Waiting) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedSharedWaitingBool.call_mut
      layoutLayoutInst extHashInst c w
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnOnce<(&'_ &'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#2}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.asked.closure_2 L H)
  core.Waiting Bool := {
  call_once :=
    core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedSharedWaitingBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnMut<(&'_ &'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#2}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.asked.closure_2 L H)
  core.Waiting Bool := {
  FnOnceInst :=
    core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnOnceTupleSharedSharedWaitingBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedSharedWaitingBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#1}<'_0, '_1, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.asked.closure_1 L H) (tupled_args : core.Waiting)
  :
  Result (Bool × (core.Relay.asked.closure_1 L H))
  := do
  let (i, b) := c
  if tupled_args.peer = i
  then
    let b1 ←
      bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq tupled_args.digest b
    ok (b1, c)
  else ok (false, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#1}<'_0, '_1, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.asked.closure_1 L H) (w : core.Waiting) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
      layoutLayoutInst extHashInst c w
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#1}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.asked.closure_1 L H)
  core.Waiting Bool := {
  call_once :=
    core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure#1}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.asked.closure_1 L H)
  core.Waiting Bool := {
  FnOnceInst :=
    core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.asked.closure L H) (tupled_args : core.Kept) :
  Result (Bool × (core.Relay.asked.closure L H))
  := do
  let b ← bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq tupled_args.digest c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.asked.closure L H) (k : core.Kept) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.asked.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
      layoutLayoutInst extHashInst c k
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.asked.closure L H)
  core.Kept Bool := {
  call_once :=
    core.Relay.asked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::asked::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool {L :
  Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst : ext.Hash
  H) : core.ops.function.FnMut (core.Relay.asked.closure L H) core.Kept Bool
  := {
  FnOnceInst :=
    core.Relay.asked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.asked.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (digest : bytes.bytes.Bytes) (salt : Slice Std.U8)
  (held : Slice Std.U8) :
  Result (Bool × (core.Relay L H))
  := do
  let s := alloc.vec.Vec.deref self.kept
  let i ← core.slice.Slice.iter s
  let (o, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      (core.Relay.asked.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
      layoutLayoutInst extHashInst) i digest
  match o with
  | none =>
    let self1 ←
      core.Relay.refuse layoutLayoutInst extHashInst self sender digest
    ok (true, self1)
  | some k =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept)
        self.kept k
    let len := alloc.vec.Vec.len k1.digests
    let o1 ← wire.read_bits held len
    match o1 with
    | none => ok (false, self)
    | some bits =>
      let i1 ← core.num.Usize.div_ceil len 8#usize
      let prints ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) held
          { start := i1 }
      let i2 := Slice.len prints
      let s1 := alloc.vec.Vec.deref bits
      let i3 ← core.ones s1
      let i4 ← i3 * wire.PRINT
      if i2 != i4
      then ok (false, self)
      else
        let (k2, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            core.Kept) self.kept k
        let (b, v) ← core.add k2.taken sender
        if b
        then
          let v1 := index_mut_back { k2 with taken := v }
          let k3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.Kept) v1 k
          let s2 := alloc.vec.Vec.deref k3.digests
          let s3 := alloc.vec.Vec.deref bits
          let missing ← core.missing extHashInst s2 salt s3 prints
          let k4 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.Kept) v1 k
          let d ← core.time.Duration.saturating_add k4.first self.settings.hold
          let ready ←
            core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd now d
          let k5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.Kept) v1 k
          let ((_, toss), self1) ←
            core.Relay.draw layoutLayoutInst extHashInst
              { self with kept := v1 }
          let v2 ←
            alloc.vec.Vec.push self1.waiting
              ({ peer := sender, slot := k5.slot, digest, missing, ready, toss
               } : core.Waiting)
          let s4 := alloc.vec.Vec.deref v2
          let i5 ← core.slice.Slice.iter s4
          let f ←
            core.iter.traits.iterator.Iterator.filter.default
              (core.iter.traits.iterator.IteratorSliceIter core.Waiting)
              (core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedSharedWaitingBool
              layoutLayoutInst extHashInst) i5 sender
          let i6 ←
            core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
              (core.iter.traits.iterator.IteratorSliceIter core.Waiting)
              (core.Relay.asked.closure_2.Insts.CoreOpsFunctionFnMutTupleSharedSharedWaitingBool
              layoutLayoutInst extHashInst) f
          if i6 > self1.settings.waiting
          then
            let o2 ←
              core.Relay.lowest layoutLayoutInst extHashInst
                { self1 with waiting := v2 } sender
            match o2 with
            | none => ok (true, { self1 with waiting := v2 })
            | some lowest =>
              let self2 ←
                core.Relay.turn_away layoutLayoutInst extHashInst
                  { self1 with waiting := v2 } now lowest
              ok (true, self2)
          else ok (true, { self1 with waiting := v2 })
        else
          let s2 := alloc.vec.Vec.deref self.waiting
          let i5 ← core.slice.Slice.iter s2
          let (b1, _) ←
            core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
              (core.Relay.asked.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
              layoutLayoutInst extHashInst) i5 (sender, digest)
          if b1
          then
            let v1 := index_mut_back { k2 with taken := v }
            ok (true, { self with kept := v1 })
          else
            let v1 := index_mut_back { k2 with taken := v }
            let self1 ←
              core.Relay.refuse layoutLayoutInst extHashInst
                { self with kept := v1 } sender digest
            ok (true, self1)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure#1}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.withdraw.closure_1 L H)
  (tupled_args : core.Offer) :
  Result (Bool × (core.Relay.withdraw.closure_1 L H))
  := do
  ok (tupled_args.peer != c, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure#1}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.withdraw.closure_1 L H) (o : core.Offer) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      layoutLayoutInst extHashInst c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.withdraw.closure_1 L H)
  core.Offer Bool := {
  call_once :=
    core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.withdraw.closure_1 L H)
  core.Offer Bool := {
  FnOnceInst :=
    core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.withdraw.closure L H) (tupled_args : wire.Slot) :
  Result (Bool × (core.Relay.withdraw.closure L H))
  := do
  let b ←
    core.cmp.PartialEq.ne.trait_default wire.Slot.Insts.CoreCmpPartialEqSlot
      tupled_args c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.withdraw.closure L H) (s : wire.Slot) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
      layoutLayoutInst extHashInst c s
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnOnce<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.withdraw.closure L H)
  wire.Slot Bool := {
  call_once :=
    core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{impl core::ops::function::FnMut<(&'_ chain_relay::wire::Slot,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::withdraw::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.withdraw.closure L H)
  wire.Slot Bool := {
  FnOnceInst :=
    core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSlotBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.withdraw_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (given : alloc.vec.Vec (Std.U32 × core.time.Duration))
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        core.time.Duration)) given j
    let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 self.step 1#u64
    let self1 ← core.Relay.mark layoutLayoutInst extHashInst self i i1
    ok (cont (iter1, self1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.withdraw_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (given : alloc.vec.Vec (Std.U32 × core.time.Duration)) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.withdraw_loop.body layoutLayoutInst
      extHashInst given iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.withdraw
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) (slot : wire.Slot) :
  Result (core.Relay L H)
  := do
  let i ← lift (UScalar.cast .Usize peer)
  let (ps, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) self.peers i
  let v ←
    alloc.vec.Vec.retain Global
      (core.Relay.withdraw.closure.Insts.CoreOpsFunctionFnMutTupleSharedSlotBool
      layoutLayoutInst extHashInst) ps.announced slot
  let v1 := index_mut_back { ps with announced := v }
  let o ←
    core.Relay.wanted layoutLayoutInst extHashInst { self with peers := v1 }
      slot
  match o with
  | none => ok { self with peers := v1 }
  | some w =>
    let (w1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let v2 ←
      alloc.vec.Vec.retain Global
        (core.Relay.withdraw.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
        layoutLayoutInst extHashInst) w1.offers peer
    let v3 := index_mut_back1 { w1 with offers := v2 }
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v3
        w
    let b ← alloc.vec.Vec.is_empty Global w2.offers
    if b
    then
      let (w3, v4) ← alloc.vec.Vec.remove Global v3 w
      let i1 := alloc.vec.Vec.len w3.given
      core.Relay.withdraw_loop layoutLayoutInst extHashInst
        { start := 0#usize, «end» := i1 }
        { self with wants := v4, peers := v1 } w3.given
    else ok { self with wants := v3, peers := v1 }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnMut<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure#1}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.awaited.closure_1 L H)
  (tupled_args : (Std.U32 × core.time.Duration)) :
  Result (Bool × (core.Relay.awaited.closure_1 L H))
  := do
  let (i, _) := tupled_args
  ok (decide (i = c), c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnOnce<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure#1}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.awaited.closure_1 L H)
  (p : (Std.U32 × core.time.Duration)) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
      layoutLayoutInst extHashInst c p
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnOnce<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.awaited.closure_1 L H)
  (Std.U32 × core.time.Duration) Bool := {
  call_once :=
    core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnMut<(&'_ (u32, core::time::Duration),), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.awaited.closure_1 L H)
  (Std.U32 × core.time.Duration) Bool := {
  FnOnceInst :=
    core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedPairU32DurationBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.awaited.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.awaited.closure L H) (tupled_args : core.Offer) :
  Result (Bool × (core.Relay.awaited.closure L H))
  := do
  if tupled_args.peer = c
  then ok (tupled_args.running, c)
  else ok (false, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.awaited.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.awaited.closure L H) (o : core.Offer) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.awaited.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
      layoutLayoutInst extHashInst c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.awaited.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.awaited.closure L H)
  core.Offer Bool := {
  call_once :=
    core.Relay.awaited.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::awaited::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.awaited.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.awaited.closure L H)
  core.Offer Bool := {
  FnOnceInst :=
    core.Relay.awaited.closure.Insts.CoreOpsFunctionFnOnceTupleSharedOfferBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.awaited.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.awaited
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) (slot : wire.Slot) :
  Result Bool
  := do
  let o ← core.Relay.wanted layoutLayoutInst extHashInst self slot
  match o with
  | none => ok false
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let s := alloc.vec.Vec.deref w1.offers
    let i ← core.slice.Slice.iter s
    let (b, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        (core.Relay.awaited.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
        layoutLayoutInst extHashInst) i peer
    if b
    then ok true
    else
      let w2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self.wants w
      let s1 := alloc.vec.Vec.deref w2.given
      let i1 ← core.slice.Slice.iter s1
      let (b1, _) ←
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
          (core.Relay.awaited.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedPairU32DurationBool
          layoutLayoutInst extHashInst) i1 peer
      ok b1

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::trim]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.trim_loop0.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (d : core.time.Duration) (d1 : core.time.Duration)
  (d2 : core.time.Duration) (d3 : core.time.Duration) (i : Std.Usize)
  (i1 : Std.Usize)
  (o : Option (core.num.nonzero.NonZero Std.U32
  core.num.niche_types.NonZeroU32Inner))
  (o1 : Option (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (t : L) (i5 : Std.U64) (i6 : Std.Usize)
  (o2 : Option Std.U32) (i7 : Std.Usize) (a : Array Std.U8 32#usize)
  (o3 : Option Std.U64) (v : alloc.vec.Vec wire.Slot) (i8 : Std.U64)
  (i9 : Std.U64) (o4 : Option core.time.Duration)
  (v1 : alloc.vec.Vec core.Kept) (v2 : alloc.vec.Vec core.Waiting)
  (i10 : Std.U64) (d4 : core.time.Duration) (i11 : Std.U64) (i12 : Std.U64)
  (v3 : alloc.vec.Vec core.Want) (v4 : alloc.vec.Vec core.PeerState)
  (i13 : Std.U64) (o5 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (peer : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (asked : alloc.vec.Vec wire.Slot)
  (idle : alloc.vec.Vec wire.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wire.Slot) × (alloc.vec.Vec wire.Slot)) ((alloc.vec.Vec wire.Slot) ×
    (alloc.vec.Vec wire.Slot)))
  := do
  let (o6, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o6 with
  | none => ok (done (asked, idle))
  | some k =>
    let i14 ← lift (UScalar.cast .Usize peer)
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v4 i14
    let slot ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Slot)
        ps.announced k
    let b1 ←
      core.Relay.awaited layoutLayoutInst extHashInst
        {
          settings :=
            {
              grace := d,
              hold := d1,
              timeout := d2,
              keep := d3,
              keep_least := i,
              keep_most := i1,
              share := o,
              rate := o1,
              votes := i2,
              announced := i3,
              waiting := i4,
              replay := b
            },
          layout := t,
          epoch := i5,
          n := i6,
          me := o2,
          payload := i7,
          seed := a,
          finalized := o3,
          held := v,
          reached := i8,
          owed := i9,
          replay := o4,
          kept := v1,
          waiting := v2,
          earned := i10,
          free_at := d4,
          cycle := i11,
          outer := i12,
          wants := v3,
          peers := v4,
          step := i13,
          turn := o5,
          goals := p,
          actions := v5,
          counts := c,
          hasher := pd
        } peer slot
    if b1
    then
      let asked1 ← alloc.vec.Vec.push asked slot
      ok (cont (iter1, asked1, idle))
    else
      let idle1 ← alloc.vec.Vec.push idle slot
      ok (cont (iter1, asked, idle1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::trim]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.trim_loop0
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (d : core.time.Duration)
  (d1 : core.time.Duration) (d2 : core.time.Duration) (d3 : core.time.Duration)
  (i : Std.Usize) (i1 : Std.Usize)
  (o : Option (core.num.nonzero.NonZero Std.U32
  core.num.niche_types.NonZeroU32Inner))
  (o1 : Option (core.num.nonzero.NonZero Std.U64
  core.num.niche_types.NonZeroU64Inner)) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (b : Bool) (t : L) (i5 : Std.U64) (i6 : Std.Usize)
  (o2 : Option Std.U32) (i7 : Std.Usize) (a : Array Std.U8 32#usize)
  (o3 : Option Std.U64) (v : alloc.vec.Vec wire.Slot) (i8 : Std.U64)
  (i9 : Std.U64) (o4 : Option core.time.Duration)
  (v1 : alloc.vec.Vec core.Kept) (v2 : alloc.vec.Vec core.Waiting)
  (i10 : Std.U64) (d4 : core.time.Duration) (i11 : Std.U64) (i12 : Std.U64)
  (v3 : alloc.vec.Vec core.Want) (v4 : alloc.vec.Vec core.PeerState)
  (i13 : Std.U64) (o5 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (peer : Std.U32)
  (asked : alloc.vec.Vec wire.Slot) (idle : alloc.vec.Vec wire.Slot) :
  Result ((alloc.vec.Vec wire.Slot) × (alloc.vec.Vec wire.Slot))
  := do
  loop
    (fun (iter1, asked1, idle1) => core.Relay.trim_loop0.body layoutLayoutInst
      extHashInst d d1 d2 d3 i i1 o o1 i2 i3 i4 b t i5 i6 o2 i7 a o3 v i8 i9 o4
      v1 v2 i10 d4 i11 i12 v3 v4 i13 o5 p v5 c pd peer iter1 asked1 idle1)
    (iter, asked, idle)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::trim]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.trim_loop1.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (peer : Std.U32) (idle : alloc.vec.Vec wire.Slot)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Slot)
        idle k
    let self1 ← core.Relay.withdraw layoutLayoutInst extHashInst self peer s
    ok (cont (iter1, self1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::trim]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.trim_loop1
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (peer : Std.U32) (idle : alloc.vec.Vec wire.Slot) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.trim_loop1.body layoutLayoutInst
      extHashInst peer idle iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::trim]: loop body 2:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.trim_loop2.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (peer : Std.U32) (asked : alloc.vec.Vec wire.Slot)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Slot)
        asked k
    let self1 ← core.Relay.withdraw layoutLayoutInst extHashInst self peer s
    ok (cont (iter1, self1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::trim]: loop 2:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.trim_loop2
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (peer : Std.U32) (asked : alloc.vec.Vec wire.Slot) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.trim_loop2.body layoutLayoutInst
      extHashInst peer asked iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::trim]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.trim
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) :
  Result (core.Relay L H)
  := do
  let i ← lift (UScalar.cast .Usize peer)
  let ps ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self.peers i
  let i1 := alloc.vec.Vec.len ps.announced
  let spare ← lift (core.num.Usize.saturating_sub i1 self.settings.announced)
  let (asked, idle) ←
    core.Relay.trim_loop0 layoutLayoutInst extHashInst
      { start := 0#usize, «end» := spare } self.settings.grace
      self.settings.hold self.settings.timeout self.settings.keep
      self.settings.keep_least self.settings.keep_most self.settings.share
      self.settings.rate self.settings.votes self.settings.announced
      self.settings.waiting self.settings.replay self.layout self.epoch 
      self.n self.me self.payload self.seed self.finalized self.held
      self.reached self.owed self.replay self.kept self.waiting self.earned
      self.free_at self.cycle self.outer self.wants self.peers self.step
      self.turn self.goals self.actions self.counts self.hasher peer
      (alloc.vec.Vec.new wire.Slot) (alloc.vec.Vec.new wire.Slot)
  let i2 := alloc.vec.Vec.len idle
  let self1 ←
    core.Relay.trim_loop1 layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i2 } self peer idle
  let i3 := alloc.vec.Vec.len asked
  let i4 ← lift (core.num.Usize.saturating_sub i3 self1.settings.announced)
  core.Relay.trim_loop2 layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i4 } self1 peer asked

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::want]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.want
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) :
  Result (Std.Usize × (core.Relay L H))
  := do
  let o ← core.Relay.wanted layoutLayoutInst extHashInst self slot
  match o with
  | none =>
    let w ← core.Relay.place layoutLayoutInst extHashInst self slot
    let w1 ← core.Want.new slot
    let v ← core.put self.wants w w1
    ok (w, { self with wants := v })
  | some w => ok (w, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure#1}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.announced.closure_1 L H)
  (tupled_args : core.Kept) :
  Result (Bool × (core.Relay.announced.closure_1 L H))
  := do
  let b ← wire.Slot.Insts.CoreCmpPartialEqSlot.eq tupled_args.slot c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure#1}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.announced.closure_1 L H) (k : core.Kept) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
      layoutLayoutInst extHashInst c k
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.announced.closure_1 L H)
  core.Kept Bool := {
  call_once :=
    core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.announced.closure_1 L H)
  core.Kept Bool := {
  FnOnceInst :=
    core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure}<'_0, '_1, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.announced.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.announced.closure L H)
  (tupled_args : core.Waiting) :
  Result (Bool × (core.Relay.announced.closure L H))
  := do
  let (i, s) := c
  if tupled_args.peer != i
  then ok (true, c)
  else let b ← wire.Slot.covers s tupled_args.slot
       ok (¬ b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure}<'_0, '_1, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.announced.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.announced.closure L H) (w : core.Waiting) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.announced.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
      layoutLayoutInst extHashInst c w
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.announced.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.announced.closure L H)
  core.Waiting Bool := {
  call_once :=
    core.Relay.announced.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::announced::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.announced.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.announced.closure L H)
  core.Waiting Bool := {
  FnOnceInst :=
    core.Relay.announced.closure.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.announced.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.announced
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (subject : bytes.bytes.Bytes) (frame : bytes.bytes.Bytes)
  (digest : bytes.bytes.Bytes) :
  Result (Bool × (core.Relay L H))
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref subject
  let o ← wire.read_subject s self.payload
  match o with
  | none => ok (false, self)
  | some read =>
    let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref frame
    let o1 ← core.Relay.shape layoutLayoutInst extHashInst self s1
    match o1 with
    | none => ok (false, self)
    | some shape =>
      if read.epoch != self.epoch
      then ok (true, self)
      else
        let i ← lift (UScalar.cast .Usize sender)
        if i >= self.n
        then ok (true, self)
        else
          let i1 ← lift (UScalar.cast .Usize sender)
          let ps ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.PeerState) self.peers i1
          let i2 ← lift (core.num.Usize.saturating_add ps.since 1#usize)
          let i3 ← lift (UScalar.cast .Usize sender)
          let (ps1, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              core.PeerState) self.peers i3
          let v ←
            alloc.vec.Vec.retain Global
              (core.Relay.announced.closure.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
              layoutLayoutInst extHashInst) self.waiting (sender, read.slot)
          let v1 := index_mut_back { ps1 with since := i2 }
          let self1 ←
            core.Relay.drained layoutLayoutInst extHashInst
              { self with waiting := v, peers := v1 } now
          let s2 := alloc.vec.Vec.deref self1.kept
          let i4 ← core.slice.Slice.iter s2
          let (o2, _) ←
            core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
              (core.Relay.announced.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
              layoutLayoutInst extHashInst) i4 read.slot
          let v2 ←
            match o2 with
            | none => ok self1.kept
            | some k =>
              do
              let (k1, index_mut_back1) ←
                alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                  core.Kept) self1.kept k
              let (_, v3) ← core.add k1.heard sender
              ok (index_mut_back1 { k1 with heard := v3 })
          let b ←
            core.Relay.holds layoutLayoutInst extHashInst
              { self1 with kept := v2 } read.slot
          if b
          then ok (true, { self1 with kept := v2 })
          else
            let (w, self2) ←
              core.Relay.want layoutLayoutInst extHashInst
                { self1 with kept := v2 } read.slot
            let (w1, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                core.Want) self2.wants w
            let d ← core.time.Duration.saturating_add now self2.settings.grace
            let w2 ←
              core.Want.hear w1
                {
                  peer := sender,
                  subject,
                  frame,
                  digest,
                  shape,
                  fresh := true,
                  «open» := none,
                  running := false,
                  answer := none
                } d
            let i5 ← lift (UScalar.cast .Usize sender)
            let (ps2, index_mut_back2) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                core.PeerState) self2.peers i5
            let v3 ← core.add_slot ps2.announced read.slot
            let v4 := index_mut_back1 w2
            let v5 := index_mut_back2 { ps2 with announced := v3 }
            let self3 ←
              core.Relay.trim layoutLayoutInst extHashInst
                { self2 with wants := v4, peers := v5 } sender
            ok (true, self3)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::heed]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.heed
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) :
  Result (core.Relay L H)
  := do
  let later ← core.time.Duration.saturating_add now self.settings.timeout
  let b := core.option.Option.is_none self.turn
  let o ←
    if b
    then
      do
      let b1 ← alloc.vec.Vec.is_empty Global self.wants
      if b1
      then ok self.turn
      else ok (some later)
    else ok self.turn
  let i ← lift (UScalar.cast .Usize sender)
  let ps ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self.peers i
  let b1 ←
    core.cmp.PartialOrd.le.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration ps.heard now
  if b1
  then
    let b2 ← alloc.vec.Vec.is_empty Global self.kept
    if b2
    then ok { self with turn := o }
    else
      let i1 ← lift (UScalar.cast .Usize sender)
      let (ps1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.PeerState) self.peers i1
      let i2 := alloc.vec.Vec.len self.kept
      let i3 ← i2 - 1#usize
      let k ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept)
          self.kept i3
      let newest ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone k.message
      let v ←
        alloc.vec.Vec.push self.actions (core.Action.Deliver sender newest)
      let v1 := index_mut_back { ps1 with heard := later }
      ok { self with peers := v1, turn := o, actions := v }
  else ok { self with turn := o }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::ours]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.ours
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (subject : Slice Std.U8) :
  Result Bool
  := do
  let o ← wire.read_subject subject self.payload
  match o with
  | none => ok false
  | some read => ok (read.epoch = self.epoch)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::receive]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.receive
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (sender : Std.U32) (bytes1 : bytes.bytes.Bytes) :
  Result (core.Relay L H)
  := do
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
  let b ← wire.is_relay s
  if b
  then
    let self1 ← core.Relay.admit layoutLayoutInst extHashInst self sender
    let i ← lift (UScalar.cast .Usize sender)
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) self1.peers i
    if ps.blocked
    then ok self1
    else
      let b1 ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          core.cmp.PartialEqU32 (some sender) self1.me
      if b1
      then ok self1
      else
        let i1 ← extHashInst.SIZE
        let o ← wire.Message.decode bytes1 i1 self1.payload
        let (self2, well_formed) ←
          match o with
          | none => ok (self1, false)
          | some m =>
            match m with
            | wire.Message.Announce subject frame digest =>
              do
              let s1 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref subject
              let ours ← core.Relay.ours layoutLayoutInst extHashInst self1 s1
              let (fits, self3) ←
                core.Relay.announced layoutLayoutInst extHashInst self1 now
                  sender subject frame digest
              let r ←
                if fits
                then
                  do
                  let i2 ← lift (UScalar.cast .Usize sender)
                  if i2 < self3.n
                  then
                    if ours
                    then
                      core.Relay.heed layoutLayoutInst extHashInst self3 now
                        sender
                    else ok self3
                  else ok self3
                else ok self3
              ok (r, fits)
            | wire.Message.Ask digest salt held =>
              do
              let s1 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref salt
              let s2 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref held
              let (well_formed1, self3) ←
                core.Relay.asked layoutLayoutInst extHashInst self1 now sender
                  digest s1 s2
              ok (self3, well_formed1)
            | wire.Message.Fill digest parts =>
              do
              let s1 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref digest
              let (well_formed1, self3) ←
                core.Relay.filled layoutLayoutInst extHashInst self1 now sender
                  s1 parts
              ok (self3, well_formed1)
            | wire.Message.Refuse digest =>
              do
              let s1 ←
                bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref digest
              let (well_formed1, self3) ←
                core.Relay.failed layoutLayoutInst extHashInst self1 now sender
                  s1
              ok (self3, well_formed1)
        if well_formed
        then ok self2
        else
          let i2 ← core.bump self2.counts.malformed
          ok { self2 with counts := { self2.counts with malformed := i2 } }
  else core.Relay.deliver layoutLayoutInst extHashInst self now sender bytes1

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::charge]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.charge
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (k : Std.Usize) (peer : Std.U32)
  (count : Std.Usize) (toss : Std.U64) :
  Result (Bool × (core.Relay L H))
  := do
  let kept ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept)
      self.kept k
  let i ← lift (UScalar.cast .Usize peer)
  let i1 ← count * kept.part
  let bytes1 ← lift (UScalar.cast .U64 i1)
  let i2 := alloc.vec.Vec.len kept.heard
  let s := alloc.vec.Vec.deref kept.heard
  let b ← core.slice.Slice.contains core.cmp.PartialEqU32 s peer
  let i3 ← lift (core.convert.num.FromUsizeBool.from b)
  let others ← i2 - i3
  let i4 ← core.Relay.faults layoutLayoutInst extHashInst self
  let i5 ← lift (core.num.Usize.saturating_sub others i4)
  let price ← lift (UScalar.cast .U64 i5)
  let i6 ← core.Kept.length kept
  let i7 ← self.n - 1#usize
  let i8 ← core.Relay.faults layoutLayoutInst extHashInst self
  let i9 ← i7 - i8
  let i10 ← lift (UScalar.cast .U64 i9)
  let cap ← i6 * i10
  let ps ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self.peers i
  let ps1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self.peers i
  let i11 ← self.earned - ps1.mark
  let i12 ← lift (core.num.U64.saturating_add ps.credit i11)
  let credit ← core.cmp.Ord.min.trait_default core.cmp.OrdU64 i12 cap
  let (ps2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) self.peers i
  let v := index_mut_back { ps2 with credit }
  let (ps3, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) v i
  let v1 := index_mut_back1 { ps3 with mark := self.earned }
  let o ←
    core.Relay.share layoutLayoutInst extHashInst { self with peers := v1 }
  match o with
  | none => ok (true, { self with peers := v1 })
  | some share =>
    let i13 ← bytes1 * price
    let o1 ← lift (U64.checked_sub credit i13)
    match o1 with
    | none =>
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept)
          self.kept k
      if k1.repeated
      then let i14 ← toss % price
           ok (decide (i14 < share), { self with peers := v1 })
      else ok (false, { self with peers := v1 })
    | some rest =>
      let (ps4, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.PeerState) v1 i
      let v2 := index_mut_back2 { ps4 with credit := rest }
      ok (true, { self with peers := v2 })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer::{impl core::ops::function::Fn<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::answer::{closure}<'_0, '_1, L, H>}::call]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.answer.closure.Insts.CoreOpsFunctionFnTupleSharedKeptBool.call
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.answer.closure L H) (tupled_args : core.Kept) :
  Result Bool
  := do
  let (b, v) := c
  let b1 ←
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq tupled_args.digest b
  if b1
  then
    let i := alloc.vec.Vec.len tupled_args.digests
    let i1 := alloc.vec.Vec.len v
    ok (i = i1)
  else ok false

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::answer::{closure}<'_0, '_1, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.answer.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (state : core.Relay.answer.closure L H) (args : core.Kept) :
  Result (Bool × (core.Relay.answer.closure L H))
  := do
  let b ←
    core.Relay.answer.closure.Insts.CoreOpsFunctionFnTupleSharedKeptBool.call
      layoutLayoutInst extHashInst state args
  ok (b, state)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::answer::{closure}<'_0, '_1, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.answer.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.answer.closure L H) (k : core.Kept) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.answer.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
      layoutLayoutInst extHashInst c k
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::answer::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.answer.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.answer.closure L H)
  core.Kept Bool := {
  call_once :=
    core.Relay.answer.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::answer::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.answer.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.answer.closure L H)
  core.Kept Bool := {
  FnOnceInst :=
    core.Relay.answer.closure.Insts.CoreOpsFunctionFnOnceTupleSharedKeptBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.answer.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::cycle_of]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.cycle_of
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (peer : Std.U32) :
  Result Std.U64
  := do
  let i ← lift (UScalar.cast .Usize peer)
  let running ← if i < self.n
                then ok self.cycle
                else ok self.outer
  let i1 ← lift (UScalar.cast .Usize peer)
  let ps ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self.peers i1
  core.cmp.Ord.max.trait_default core.cmp.OrdU64 ps.cycle running

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.answer
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (next : Std.Usize) :
  Result (core.Relay L H)
  := do
  let (w, v) ← alloc.vec.Vec.remove Global self.waiting next
  let cycle ←
    core.Relay.cycle_of layoutLayoutInst extHashInst { self with waiting := v }
      w.peer
  let i ← lift (UScalar.cast .Usize w.peer)
  let (i1, i2) ←
    if i < self.n
    then ok (cycle, self.outer)
    else ok (self.cycle, cycle)
  let self1 ←
    core.Relay.drained layoutLayoutInst extHashInst
      { self with waiting := v, cycle := i1, outer := i2 } now
  let s := alloc.vec.Vec.deref self1.kept
  let i3 ← core.slice.Slice.iter s
  let (o, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
      (core.Relay.answer.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
      layoutLayoutInst extHashInst) i3 (w.digest, w.missing)
  match o with
  | none =>
    core.Relay.refuse layoutLayoutInst extHashInst self1 w.peer w.digest
  | some k =>
    let s1 := alloc.vec.Vec.deref w.missing
    let i4 ← core.ones s1
    let (b, self2) ←
      core.Relay.charge layoutLayoutInst extHashInst self1 k w.peer i4 w.toss
    if b
    then
      let k1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Kept)
          self2.kept k
      let s2 := alloc.vec.Vec.deref w.missing
      let v1 ← core.Kept.fill k1 s2
      let b1 ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v1
      let fill ← wire.Message.encode (wire.Message.Fill w.digest b1)
      let (o1, d) ←
        match self2.settings.rate with
        | none => ok (none, self2.free_at)
        | some rate =>
          do
          let i5 ← bytes.bytes.Bytes.len fill
          let i6 ← lift (UScalar.cast .U64 i5)
          let i7 ← core.num.U64.saturating_mul i6 1000000000#u64
          let i8 ←
            core.num.nonzero.NonZero.get
              U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner rate
          let i9 ← i7 / i8
          let gap ← core.time.Duration.from_nanos i9
          let d1 ← core.SLACK
          let d2 ← core.time.Duration.saturating_sub now d1
          let d3 ←
            core.cmp.Ord.max.trait_default core.time.Duration.Insts.CoreCmpOrd
              self2.free_at d2
          let d4 ← core.time.Duration.saturating_add d3 gap
          ok (self2.settings.rate, d4)
      let i5 ← core.bump self2.counts.filled
      let i6 ← bytes.bytes.Bytes.len fill
      let i7 ← lift (UScalar.cast .U64 i6)
      let i8 ← lift (core.num.U64.saturating_add self2.counts.filled_bytes i7)
      let i9 ← lift (core.num.U64.saturating_add cycle 1#u64)
      let i10 ← lift (UScalar.cast .Usize w.peer)
      let (ps, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.PeerState) self2.peers i10
      let v2 ← alloc.vec.Vec.push self2.actions (core.Action.Send w.peer fill)
      let v3 := index_mut_back { ps with cycle := i9 }
      ok
        {
          self2
            with
            settings := { self2.settings with rate := o1 },
            free_at := d,
            peers := v3,
            actions := v2,
            counts := { self2.counts with filled := i5, filled_bytes := i8 }
        }
    else core.Relay.refuse layoutLayoutInst extHashInst self2 w.peer w.digest

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::ahead]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.ahead
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (i : Std.Usize) (j : Std.Usize) :
  Result Bool
  := do
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Waiting)
      self.waiting i
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Waiting)
      self.waiting j
  let i1 ← lift (UScalar.cast .Usize a.peer)
  let i2 ← lift (core.convert.num.FromU64Bool.from (i1 >= self.n))
  let i3 ← core.Relay.cycle_of layoutLayoutInst extHashInst self a.peer
  let i4 ← lift (UScalar.cast .Usize b.peer)
  let i5 ← lift (core.convert.num.FromU64Bool.from (i4 >= self.n))
  let i6 ← core.Relay.cycle_of layoutLayoutInst extHashInst self b.peer
  Array.Insts.CoreCmpPartialOrdArray.lt core.cmp.PartialOrdU64
    (Array.make 3#usize [ i2, i3, a.toss ])
    (Array.make 3#usize [ i5, i6, b.toss ])

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::next]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.next_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (s : core.Settings) (t : L) (i : Std.U64) (i1 : Std.Usize)
  (o : Option Std.U32) (i2 : Std.Usize) (a : Array Std.U8 32#usize)
  (o1 : Option Std.U64) (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64)
  (i4 : Std.U64) (o2 : Option core.time.Duration)
  (v1 : alloc.vec.Vec core.Kept) (v2 : alloc.vec.Vec core.Waiting)
  (i5 : Std.U64) (d : core.time.Duration) (i6 : Std.U64) (i7 : Std.U64)
  (v3 : alloc.vec.Vec core.Want) (v4 : alloc.vec.Vec core.PeerState)
  (i8 : Std.U64) (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (now : core.time.Duration)
  (iter : core.ops.range.Range Std.Usize) (seen : alloc.vec.Vec Bool)
  (best : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool)
    × (Option Std.Usize)) (Option Std.Usize))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done best)
  | some i9 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Waiting)
        v2 i9
    let peer ← lift (UScalar.cast .Usize w.peer)
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Waiting)
        v2 i9
    let b ←
      core.cmp.PartialOrd.le.trait_default
        core.time.Duration.Insts.CoreCmpPartialOrdDuration w1.ready now
    if b
    then
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) seen
          peer
      if b1
      then ok (cont (iter1, seen, best))
      else
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
            seen peer
        let (seen1, first) ←
          match best with
          | none => let seen2 := index_mut_back true
                    ok (seen2, true)
          | some j =>
            do
            let first1 ←
              core.Relay.ahead layoutLayoutInst extHashInst
                {
                  settings := s,
                  layout := t,
                  epoch := i,
                  n := i1,
                  me := o,
                  payload := i2,
                  seed := a,
                  finalized := o1,
                  held := v,
                  reached := i3,
                  owed := i4,
                  replay := o2,
                  kept := v1,
                  waiting := v2,
                  earned := i5,
                  free_at := d,
                  cycle := i6,
                  outer := i7,
                  wants := v3,
                  peers := v4,
                  step := i8,
                  turn := o3,
                  goals := p,
                  actions := v5,
                  counts := c,
                  hasher := pd
                } i9 j
            let seen2 := index_mut_back true
            ok (seen2, first1)
        if first
        then ok (cont (iter1, seen1, o4))
        else ok (cont (iter1, seen1, best))
    else ok (cont (iter1, seen, best))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::next]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.next_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (s : core.Settings)
  (t : L) (i : Std.U64) (i1 : Std.Usize) (o : Option Std.U32) (i2 : Std.Usize)
  (a : Array Std.U8 32#usize) (o1 : Option Std.U64)
  (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64) (i4 : Std.U64)
  (o2 : Option core.time.Duration) (v1 : alloc.vec.Vec core.Kept)
  (v2 : alloc.vec.Vec core.Waiting) (i5 : Std.U64) (d : core.time.Duration)
  (i6 : Std.U64) (i7 : Std.U64) (v3 : alloc.vec.Vec core.Want)
  (v4 : alloc.vec.Vec core.PeerState) (i8 : Std.U64)
  (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (now : core.time.Duration)
  (seen : alloc.vec.Vec Bool) (best : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, seen1, best1) => core.Relay.next_loop.body layoutLayoutInst
      extHashInst s t i i1 o i2 a o1 v i3 i4 o2 v1 v2 i5 d i6 i7 v3 v4 i8 o3 p
      v5 c pd now iter1 seen1 best1)
    (iter, seen, best)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::next]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.next
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (Option Std.Usize)
  := do
  let b ←
    core.cmp.PartialOrd.lt.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration now self.free_at
  if b
  then ok none
  else
    let i := alloc.vec.Vec.len self.peers
    let seen ← alloc.vec.from_elem core.clone.CloneBool false i
    let i1 := alloc.vec.Vec.len self.waiting
    core.Relay.next_loop layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i1 } self.settings self.layout self.epoch
      self.n self.me self.payload self.seed self.finalized self.held
      self.reached self.owed self.replay self.kept self.waiting self.earned
      self.free_at self.cycle self.outer self.wants self.peers self.step
      self.turn self.goals self.actions self.counts self.hasher now seen none

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::serve]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.serve_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (self : core.Relay L H) :
  Result (ControlFlow (core.Relay L H) (core.Relay L H))
  := do
  let o ← core.Relay.next layoutLayoutInst extHashInst self now
  match o with
  | none => ok (done self)
  | some next =>
    let self1 ← core.Relay.answer layoutLayoutInst extHashInst self now next
    ok (cont self1)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::serve]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.serve_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (self : core.Relay L H) :
  Result (core.Relay L H)
  := do
  loop
    (fun self1 => core.Relay.serve_loop.body layoutLayoutInst extHashInst now
      self1)
    self

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::serve]:
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.serve
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  core.Relay.serve_loop layoutLayoutInst extHashInst now self

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer::{impl core::ops::function::Fn<(&'_ chain_relay::core::Kept,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::answer::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.answer.closure.Insts.CoreOpsFunctionFnTupleSharedKeptBool {L :
  Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst : ext.Hash
  H) : core.ops.function.Fn (core.Relay.answer.closure L H) core.Kept Bool := {
  FnMutInst :=
    core.Relay.answer.closure.Insts.CoreOpsFunctionFnMutTupleSharedKeptBool
    layoutLayoutInst extHashInst
  call :=
    core.Relay.answer.closure.Insts.CoreOpsFunctionFnTupleSharedKeptBool.call
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::parts]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.parts_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (b : bytes.bytes.Bytes) (v : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (parts : alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H) ×
    (alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))))
    ((alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) × (core.Relay
    L H)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, self))
  | some j =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
    let (o1, self1) ← core.Relay.part layoutLayoutInst extHashInst self s i
    match o1 with
    | none => ok (cont (iter1, self1, parts))
    | some part =>
      let parts1 ← alloc.vec.Vec.push parts part
      ok (cont (iter1, self1, parts1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::parts]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.parts_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (b : bytes.bytes.Bytes) (v : alloc.vec.Vec Std.U32)
  (parts : alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) :
  Result ((alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) ×
    (core.Relay L H))
  := do
  loop
    (fun (iter1, self1, parts1) => core.Relay.parts_loop.body layoutLayoutInst
      extHashInst b v iter1 self1 parts1)
    (iter, self, parts)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::parts]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.parts
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (offer : core.Offer) :
  Result ((alloc.vec.Vec (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8))) ×
    (core.Relay L H))
  := do
  let i := alloc.vec.Vec.len offer.shape.signers
  core.Relay.parts_loop layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } self offer.subject offer.shape.signers
    (alloc.vec.Vec.new (bytes.bytes.Bytes × (alloc.vec.Vec Std.U8)))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure#1}<'_0, '_1, '_2, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.can_pin.closure_1 L H) (tupled_args : core.Vote)
  :
  Result (Bool × (core.Relay.can_pin.closure_1 L H))
  := do
  let (s, b, d) := c
  let b1 ← core.same tupled_args.subject s
  if b1
  then
    if b
    then ok (true, c)
    else
      let b2 ←
        core.cmp.PartialOrd.gt.trait_default
          core.time.Duration.Insts.CoreCmpPartialOrdDuration tupled_args.pinned
          d
      ok (b2, c)
  else ok (false, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure#1}<'_0, '_1, '_2, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.can_pin.closure_1 L H) (v : core.Vote) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
      layoutLayoutInst extHashInst c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure#1}<'_0, '_1, '_2, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.can_pin.closure_1 L H)
  core.Vote Bool := {
  call_once :=
    core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure#1}<'_0, '_1, '_2, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.can_pin.closure_1 L H)
  core.Vote Bool := {
  FnOnceInst :=
    core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnMut<(&'_ &'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.can_pin.closure L H) (tupled_args : core.Vote) :
  Result (Bool × (core.Relay.can_pin.closure L H))
  := do
  let b ←
    core.cmp.PartialOrd.gt.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration tupled_args.pinned c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnOnce<(&'_ &'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedVoteBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.can_pin.closure L H) (v : core.Vote) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool.call_mut
      layoutLayoutInst extHashInst c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnOnce<(&'_ &'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.can_pin.closure L H)
  core.Vote Bool := {
  call_once :=
    core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedVoteBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{impl core::ops::function::FnMut<(&'_ &'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::can_pin::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.can_pin.closure L H)
  core.Vote Bool := {
  FnOnceInst :=
    core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedVoteBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.can_pin
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (subject : Slice Std.U8) (signer : Std.U32) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref self.peers
  let i ← lift (UScalar.cast .Usize signer)
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      s i
  match o with
  | none => ok false
  | some peer =>
    let s1 := alloc.vec.Vec.deref peer.votes
    let i1 ← core.slice.Slice.iter s1
    let f ←
      core.iter.traits.iterator.Iterator.filter.default
        (core.iter.traits.iterator.IteratorSliceIter core.Vote)
        (core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool
        layoutLayoutInst extHashInst) i1 now
    let i2 ←
      core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
        (core.iter.traits.iterator.IteratorSliceIter core.Vote)
        (core.Relay.can_pin.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedVoteBool
        layoutLayoutInst extHashInst) f
    let i3 ← 2#usize * i2
    let s2 := alloc.vec.Vec.deref peer.votes
    let i4 ← core.slice.Slice.iter s2
    let (b, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        (core.Relay.can_pin.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
        layoutLayoutInst extHashInst) i4 (subject, i3 < self.settings.votes,
        now)
    ok b

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::pin]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.pin
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (subject : Slice Std.U8) (signer : Std.U32) :
  Result (Bool × (core.Relay L H))
  := do
  let pins ←
    core.Relay.can_pin layoutLayoutInst extHashInst self now subject signer
  if pins
  then
    let i ← lift (UScalar.cast .Usize signer)
    let ps ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) self.peers i
    let o ← core.PeerState.voted ps subject
    match o with
    | none => ok (true, self)
    | some k =>
      let d ← core.time.Duration.saturating_add now self.settings.keep
      let i1 ← lift (UScalar.cast .Usize signer)
      let (ps1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.PeerState) self.peers i1
      let (v, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Vote) ps1.votes k
      let v1 := index_mut_back1 { v with pinned := d }
      let v2 := index_mut_back { ps1 with votes := v1 }
      ok (true, { self with peers := v2 })
  else ok (false, self)

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in::{impl core::ops::function::Fn<(&'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::open_in::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.open_in.closure.Insts.CoreOpsFunctionFnTupleSharedOfferBool {L :
  Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst : ext.Hash
  H) : core.ops.function.Fn (core.Relay.open_in.closure L H) core.Offer Bool
  := {
  FnMutInst :=
    core.Relay.open_in.closure.Insts.CoreOpsFunctionFnMutTupleSharedOfferBool
    layoutLayoutInst extHashInst
  call :=
    core.Relay.open_in.closure.Insts.CoreOpsFunctionFnTupleSharedOfferBool.call
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure#1}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.block.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.block.closure_1 L H) (tupled_args : core.Waiting)
  :
  Result (Bool × (core.Relay.block.closure_1 L H))
  := do
  ok (tupled_args.peer != c, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure#1}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.block.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.block.closure_1 L H) (w : core.Waiting) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.block.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
      layoutLayoutInst extHashInst c w
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.block.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.block.closure_1 L H)
  core.Waiting Bool := {
  call_once :=
    core.Relay.block.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Waiting,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure#1}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.block.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.block.closure_1 L H)
  core.Waiting Bool := {
  FnOnceInst :=
    core.Relay.block.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedWaitingBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.block.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.block.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.block.closure L H) (tupled_args : core.Vote) :
  Result (Bool × (core.Relay.block.closure L H))
  := do
  let b ←
    core.cmp.PartialOrd.gt.trait_default
      core.time.Duration.Insts.CoreCmpPartialOrdDuration tupled_args.pinned c
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.block.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.block.closure L H) (v : core.Vote) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.block.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
      layoutLayoutInst extHashInst c v
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.block.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool {L
  : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.block.closure L H)
  core.Vote Bool := {
  call_once :=
    core.Relay.block.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Vote,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::block::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.block.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool {L :
  Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst : ext.Hash
  H) : core.ops.function.FnMut (core.Relay.block.closure L H) core.Vote Bool
  := {
  FnOnceInst :=
    core.Relay.block.closure.Insts.CoreOpsFunctionFnOnceTupleSharedVoteBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.block.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.block_loop.body
  (now : core.time.Duration) (peer : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    core.Want)) (alloc.vec.Vec core.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some w =>
    let (w1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
        v w
    let w2 ← core.Want.blocked w1 now peer
    let v1 := index_mut_back w2
    ok (cont (iter1, v1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.block_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want)
  (now : core.time.Duration) (peer : Std.U32) :
  Result (alloc.vec.Vec core.Want)
  := do
  loop
    (fun (iter1, v1) => core.Relay.block_loop.body now peer iter1 v1)
    (iter, v)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.block
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (peer : Std.U32) (blocked : Bool) :
  Result (core.Relay L H)
  := do
  let self1 ← core.Relay.admit layoutLayoutInst extHashInst self peer
  let i ← lift (UScalar.cast .Usize peer)
  let (ps, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) self1.peers i
  if blocked
  then
    let v := index_mut_back { ps with blocked := true }
    let i1 ← lift (UScalar.cast .Usize peer)
    let (ps1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v i1
    let v1 ←
      alloc.vec.Vec.retain Global
        (core.Relay.block.closure.Insts.CoreOpsFunctionFnMutTupleSharedVoteBool
        layoutLayoutInst extHashInst) ps1.votes now
    let v2 ←
      alloc.vec.Vec.retain Global
        (core.Relay.block.closure_1.Insts.CoreOpsFunctionFnMutTupleSharedWaitingBool
        layoutLayoutInst extHashInst) self1.waiting peer
    let v3 := index_mut_back1 { ps1 with votes := v1 }
    let self2 ←
      core.Relay.drained layoutLayoutInst extHashInst
        { self1 with waiting := v2, peers := v3 } now
    let i2 := alloc.vec.Vec.len self2.wants
    let v4 ←
      core.Relay.block_loop { start := 0#usize, «end» := i2 } self2.wants now
        peer
    ok { self2 with wants := v4 }
  else
    let v := index_mut_back { ps with blocked := false }
    ok { self1 with peers := v }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::width]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.width
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result Std.Usize
  := do
  match self.settings.share with
  | none => ok core.num.Usize.MAX
  | some share =>
    let i ←
      core.num.nonzero.NonZero.get
        U32.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU32Inner share
    ok (UScalar.cast .Usize i)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::keys]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.keys
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (want : core.Want) (k : Std.Usize)
  (missing : Std.Usize) (secret : Std.U64) (busy : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let offer ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let i ← lift (UScalar.cast .Usize offer.peer)
  let peer ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self.peers i
  let parts := alloc.vec.Vec.len offer.shape.signers
  let i1 := alloc.vec.Vec.len want.offers
  let i2 ← core.Relay.faults layoutLayoutInst extHashInst self
  let i3 ← 1#usize + i2
  let price ← lift (core.num.Usize.saturating_sub i1 i3)
  let i4 ← core.Relay.faults layoutLayoutInst extHashInst self
  let i5 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize missing i4
  let owed ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i5 parts
  let i6 ← core.Relay.width layoutLayoutInst extHashInst self
  let i7 ← core.num.Usize.saturating_mul peer.since i6
  let i8 ← core.num.Usize.saturating_mul i7 parts
  let i9 ← owed * price
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref offer.subject
  let o ← core.PeerState.voted peer s
  let silent := core.option.Option.is_none o
  let i10 ← core.cost missing parts
  let lacking ← lift (UScalar.cast .U64 i10)
  let marked ← lift (core.convert.num.FromU64Bool.from (peer.failed > 0#u64))
  let busy1 ← lift (core.convert.num.FromU64Bool.from busy)
  let i11 ← lift (core.convert.num.FromU64Bool.from (i8 < i9))
  let i12 ← lift (core.convert.num.FromU64Bool.from silent)
  let s1 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        marked, busy1, peer.failed, i11, i12, lacking, peer.asked
        ]))
  let keys ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
  let v ← core.order_toss extHashInst secret offer.peer
  let s2 := alloc.vec.Vec.deref v
  core.widen keys s2

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::look::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Rank,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::look::{closure}<'_0, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.look.closure L H) (tupled_args : core.Rank) :
  Result (Bool × (core.Relay.look.closure L H))
  := do
  let b ←
    core.cmp.PartialOrd.lt.trait_default (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec
      Global Global core.cmp.PartialOrdU64) c tupled_args.keys
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::look::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Rank,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::look::{closure}<'_0, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.look.closure.Insts.CoreOpsFunctionFnOnceTupleSharedRankBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.look.closure L H) (r : core.Rank) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool.call_mut
      layoutLayoutInst extHashInst c r
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::look::{impl core::ops::function::FnOnce<(&'_ chain_relay::core::Rank,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::look::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.look.closure.Insts.CoreOpsFunctionFnOnceTupleSharedRankBool {L :
  Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst : ext.Hash
  H) : core.ops.function.FnOnce (core.Relay.look.closure L H) core.Rank Bool
  := {
  call_once :=
    core.Relay.look.closure.Insts.CoreOpsFunctionFnOnceTupleSharedRankBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::look::{impl core::ops::function::FnMut<(&'_ chain_relay::core::Rank,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::look::{closure}<'_0, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool {L :
  Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst : ext.Hash
  H) : core.ops.function.FnMut (core.Relay.look.closure L H) core.Rank Bool
  := {
  FnOnceInst :=
    core.Relay.look.closure.Insts.CoreOpsFunctionFnOnceTupleSharedRankBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::look]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.look
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (want : core.Want) (k : Std.Usize)
  (secret : Std.U64) (busy : Bool) (survey : core.Survey) :
  Result ((core.Relay L H) × core.Survey)
  := do
  let offer ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let (parts, self1) ← core.Relay.parts layoutLayoutInst extHashInst self offer
  let i := alloc.vec.Vec.len offer.shape.signers
  let i1 := alloc.vec.Vec.len parts
  let missing ← i - i1
  if missing = 0#usize
  then
    let s := alloc.vec.Vec.deref parts
    let o ← core.join layoutLayoutInst extHashInst self1.layout self1.n offer s
    match o with
    | none =>
      if offer.running
      then ok (self1, survey)
      else
        let keys ←
          core.Relay.keys layoutLayoutInst extHashInst self1 want k missing
            secret busy
        let s1 := alloc.vec.Vec.deref survey.order
        let i2 ← core.slice.Slice.iter s1
        let (o1, _) ←
          core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
            (core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool
            layoutLayoutInst extHashInst) i2 keys
        let i3 := alloc.vec.Vec.len survey.order
        let «at» ← lift (core.option.Option.unwrap_or o1 i3)
        let v ← core.put survey.order «at» ({ keys, offer := k } : core.Rank)
        ok (self1, { survey with order := v })
    | some message =>
      let s1 := alloc.vec.Vec.deref want.gave
      let b ← core.slice.Slice.contains core.cmp.PartialEqU32 s1 offer.peer
      if b
      then
        let v ← alloc.vec.Vec.push survey.again (k, message)
        ok (self1, { survey with again := v })
      else ok (self1, { survey with rebuilt := (some (k, message)) })
  else
    if offer.running
    then ok (self1, survey)
    else
      let keys ←
        core.Relay.keys layoutLayoutInst extHashInst self1 want k missing
          secret busy
      let s := alloc.vec.Vec.deref survey.order
      let i2 ← core.slice.Slice.iter s
      let (o, _) ←
        core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
          (core.Relay.look.closure.Insts.CoreOpsFunctionFnMutTupleSharedRankBool
          layoutLayoutInst extHashInst) i2 keys
      let i3 := alloc.vec.Vec.len survey.order
      let «at» ← lift (core.option.Option.unwrap_or o i3)
      let v ← core.put survey.order «at» ({ keys, offer := k } : core.Rank)
      ok (self1, { survey with order := v })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::busy]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.busy_loop0_loop0.body
  (v : alloc.vec.Vec core.Want) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (busy : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done busy)
  | some k =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v w
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        w1.offers k
    if o1.running
    then
      let w2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v
          w
      let o2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
          w2.offers k
      let i ← lift (UScalar.cast .Usize o2.peer)
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          busy i
      let busy1 := index_mut_back true
      ok (cont (iter1, busy1))
    else ok (cont (iter1, busy))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::busy]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.busy_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want)
  (busy : alloc.vec.Vec Bool) (w : Std.Usize) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, busy1) => core.Relay.busy_loop0_loop0.body v w iter1 busy1)
    (iter, busy)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::busy]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.busy_loop0.body
  (v : alloc.vec.Vec core.Want) (iter : core.ops.range.Range Std.Usize)
  (busy : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done busy)
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v w
    let i := alloc.vec.Vec.len w1.offers
    let busy1 ←
      core.Relay.busy_loop0_loop0 { start := 0#usize, «end» := i } v busy w
    ok (cont (iter1, busy1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::busy]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.busy_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want)
  (busy : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, busy1) => core.Relay.busy_loop0.body v iter1 busy1)
    (iter, busy)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::busy]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.busy
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) :
  Result (alloc.vec.Vec Bool)
  := do
  let busy ← alloc.vec.from_elem core.clone.CloneBool false self.n
  let i := alloc.vec.Vec.len self.wants
  core.Relay.busy_loop0 { start := 0#usize, «end» := i } self.wants busy

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::survey]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.survey_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (s : wire.Slot) (v : alloc.vec.Vec core.Offer)
  (o : Option core.time.Duration) (i : Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (d : core.time.Duration) (o1 : Option Std.Usize)
  (v2 : alloc.vec.Vec (Std.U32 × core.time.Duration))
  (v3 : alloc.vec.Vec Std.U32) (secret : Std.U64) (busy : alloc.vec.Vec Bool)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (survey : core.Survey) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H) ×
    core.Survey) (core.Survey × (core.Relay L H)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done (survey, self))
  | some k =>
    let offer ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer) v
        k
    let b := core.option.Option.is_none survey.rebuilt
    if b
    then
      if offer.fresh
      then
        let i1 ← lift (UScalar.cast .Usize offer.peer)
        let ps ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            core.PeerState) self.peers i1
        if ps.blocked
        then ok (cont (iter1, self, survey))
        else
          let i2 ← lift (UScalar.cast .Usize offer.peer)
          let b1 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
              busy i2
          let (self1, survey1) ←
            core.Relay.look layoutLayoutInst extHashInst self
              {
                slot := s,
                offers := v,
                due := o,
                reach := i,
                asked := v1,
                began := d,
                parked := o1,
                given := v2,
                gave := v3
              } k secret b1 survey
          ok (cont (iter1, self1, survey1))
      else ok (cont (iter1, self, survey))
    else ok (cont (iter1, self, survey))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::survey]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.survey_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (s : wire.Slot) (v : alloc.vec.Vec core.Offer)
  (o : Option core.time.Duration) (i : Std.Usize) (v1 : alloc.vec.Vec Std.U32)
  (d : core.time.Duration) (o1 : Option Std.Usize)
  (v2 : alloc.vec.Vec (Std.U32 × core.time.Duration))
  (v3 : alloc.vec.Vec Std.U32) (secret : Std.U64) (busy : alloc.vec.Vec Bool)
  (survey : core.Survey) :
  Result (core.Survey × (core.Relay L H))
  := do
  loop
    (fun (iter1, self1, survey1) => core.Relay.survey_loop.body
      layoutLayoutInst extHashInst s v o i v1 d o1 v2 v3 secret busy iter1
      self1 survey1)
    (iter, self, survey)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::survey]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.survey
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (want : core.Want) (secret : Std.U64) :
  Result (core.Survey × (core.Relay L H))
  := do
  let busy ← core.Relay.busy layoutLayoutInst extHashInst self
  let i := alloc.vec.Vec.len want.offers
  core.Relay.survey_loop layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } self want.slot want.offers want.due
    want.reach want.asked want.began want.parked want.given want.gave secret
    busy
    {
      order := (alloc.vec.Vec.new core.Rank),
      rebuilt := none,
      again := (alloc.vec.Vec.new (Std.Usize × bytes.bytes.Bytes))
    }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::give_again]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.give_again_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (again : Slice (Std.Usize × bytes.bytes.Bytes))
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (want : core.Want) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H) ×
    core.Want) ((core.Relay L H) × core.Want))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, want))
  | some j =>
    let (k, _) ← Slice.index_usize again j
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        want.offers k
    let (o2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        core.Offer) want.offers k
    let self1 ←
      core.Relay.mark layoutLayoutInst extHashInst self o1.peer self.step
    let i ← core.bump self1.counts.rebuilt
    let (_, b) ← Slice.index_usize again j
    let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone b
    let v ← alloc.vec.Vec.push self1.actions (core.Action.Deliver o1.peer b1)
    let v1 := index_mut_back { o2 with fresh := false }
    ok (cont (iter1,
      { self1 with actions := v, counts := { self1.counts with rebuilt := i } },
      { want with offers := v1 }))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::give_again]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.give_again_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (want : core.Want) (again : Slice (Std.Usize × bytes.bytes.Bytes)) :
  Result ((core.Relay L H) × core.Want)
  := do
  loop
    (fun (iter1, self1, want1) => core.Relay.give_again_loop.body
      layoutLayoutInst extHashInst again iter1 self1 want1)
    (iter, self, want)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::give_again]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.give_again
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (want : core.Want)
  (again : Slice (Std.Usize × bytes.bytes.Bytes)) :
  Result ((core.Relay L H) × core.Want)
  := do
  let i := Slice.len again
  core.Relay.give_again_loop layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } self want again

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::claim]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.claim_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (b : bytes.bytes.Bytes)
  (v : alloc.vec.Vec Std.U32) (salt : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (claimed : alloc.vec.Vec Bool) (prints : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H) ×
    (alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U8)) ((core.Relay L H) ×
    (alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, claimed, prints))
  | some j =>
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
    let (pinned, self1) ←
      core.Relay.pin layoutLayoutInst extHashInst self now s i
    let claimed1 ← alloc.vec.Vec.push claimed pinned
    if pinned
    then
      let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v j
      let (o1, self2) ←
        core.Relay.part layoutLayoutInst extHashInst self1 s1 i1
      match o1 with
      | none => ok (cont (iter1, self2, claimed1, prints))
      | some p =>
        let (_, digest) := p
        let s2 := alloc.vec.Vec.deref digest
        let a ← core.fingerprint extHashInst salt s2
        let s3 ← lift (Array.to_slice a)
        let prints1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 prints s3
        ok (cont (iter1, self2, claimed1, prints1))
    else ok (cont (iter1, self1, claimed1, prints))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::claim]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.claim_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (now : core.time.Duration) (b : bytes.bytes.Bytes)
  (v : alloc.vec.Vec Std.U32) (salt : Slice Std.U8)
  (claimed : alloc.vec.Vec Bool) (prints : alloc.vec.Vec Std.U8) :
  Result ((core.Relay L H) × (alloc.vec.Vec Bool) × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, claimed1, prints1) => core.Relay.claim_loop.body
      layoutLayoutInst extHashInst now b v salt iter1 self1 claimed1 prints1)
    (iter, self, claimed, prints)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::claim]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.claim
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (offer : core.Offer) (salt : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × (core.Relay L H))
  := do
  let i := alloc.vec.Vec.len offer.shape.signers
  let (self1, claimed, prints) ←
    core.Relay.claim_loop layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i } self now offer.subject
      offer.shape.signers salt (alloc.vec.Vec.new Bool) (alloc.vec.Vec.new
      Std.U8)
  let s := alloc.vec.Vec.deref claimed
  let held ← wire.write_bits (alloc.vec.Vec.new Std.U8) s
  let s1 := alloc.vec.Vec.deref prints
  let held1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 held s1
  ok (held1, self1)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::ask]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.ask
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (want : core.Want) (k : Std.Usize) (salt : bytes.bytes.Bytes) :
  Result ((core.Relay L H) × core.Want)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref salt
  let (v, self1) ← core.Relay.claim layoutLayoutInst extHashInst self now o s
  let held ← bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from v
  let o1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let o2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let digest ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone o2.digest
  let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone salt
  let b1 ← wire.Message.encode (wire.Message.Ask digest b held)
  let v1 ← alloc.vec.Vec.push self1.actions (core.Action.Send o1.peer b1)
  let i ← core.bump self1.counts.asked
  let (offer, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let (b2, v2) ← core.add want.asked o1.peer
  let i1 ←
    if b2
    then ok (core.num.Usize.saturating_add want.reach 1#usize)
    else ok want.reach
  let i2 ← lift (UScalar.cast .Usize o1.peer)
  let (ps, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) self1.peers i2
  let v3 := index_mut_back1 { ps with since := 0#usize }
  let i3 ← lift (UScalar.cast .Usize o1.peer)
  let (ps1, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) v3 i3
  let v4 := index_mut_back2 { ps1 with asked := self1.step }
  let v5 :=
    index_mut_back
      { offer with fresh := false, «open» := (some now), running := true }
  ok
    ({
       self1
         with
         peers := v4, actions := v1, counts := { self1.counts with asked := i }
     }, { want with offers := v5, reach := i1, asked := v2 })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::lacking::{impl core::ops::function::FnMut<(&'_ &'_ u32,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::lacking::{closure}<'_0, '_1, '_2, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.lacking.closure L H) (tupled_args : Std.U32) :
  Result (Bool × (core.Relay.lacking.closure L H))
  := do
  let (r, d, o) := c
  let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref o.subject
  let b ← core.Relay.can_pin layoutLayoutInst extHashInst r d s tupled_args
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::lacking::{impl core::ops::function::FnOnce<(&'_ &'_ u32,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::lacking::{closure}<'_0, '_1, '_2, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.lacking.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU32Bool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.lacking.closure L H) (i : Std.U32) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool.call_mut
      layoutLayoutInst extHashInst c i
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::lacking::{impl core::ops::function::FnOnce<(&'_ &'_ u32,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::lacking::{closure}<'_0, '_1, '_2, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.lacking.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU32Bool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.lacking.closure L H)
  Std.U32 Bool := {
  call_once :=
    core.Relay.lacking.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU32Bool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::lacking::{impl core::ops::function::FnMut<(&'_ &'_ u32,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::lacking::{closure}<'_0, '_1, '_2, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.lacking.closure L H)
  Std.U32 Bool := {
  FnOnceInst :=
    core.Relay.lacking.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedU32Bool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::lacking]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.lacking
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (offer : core.Offer) :
  Result Std.Usize
  := do
  let i := alloc.vec.Vec.len offer.shape.signers
  let s := alloc.vec.Vec.deref offer.shape.signers
  let i1 ← core.slice.Slice.iter s
  let f ←
    core.iter.traits.iterator.Iterator.filter.default
      (core.iter.traits.iterator.IteratorSliceIter Std.U32)
      (core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool
      layoutLayoutInst extHashInst) i1 (self, now, offer)
  let i2 ←
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (core.iter.traits.iterator.IteratorSliceIter Std.U32)
      (core.Relay.lacking.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedU32Bool
      layoutLayoutInst extHashInst) f
  i - i2

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::round]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.round_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (order : Slice core.Rank)
  (salt : bytes.bytes.Bytes) (least : Std.Usize) (self : core.Relay L H)
  (want : core.Want) (gap : Std.Usize) (most : Std.Usize) (count : Std.Usize)
  (more : Bool) :
  Result (ControlFlow ((core.Relay L H) × core.Want × Std.Usize × Std.Usize ×
    Std.Usize × Bool) ((core.Relay L H) × core.Want))
  := do
  if more
  then
    let i := Slice.len order
    if count < i
    then
      let r ← Slice.index_usize order count
      let o ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
          want.offers r.offer
      let parts := alloc.vec.Vec.len o.shape.signers
      let o1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
          want.offers r.offer
      let lacking ← core.Relay.lacking layoutLayoutInst extHashInst self now o1
      let i1 ← core.Relay.faults layoutLayoutInst extHashInst self
      let i2 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize lacking i1
      let i3 ← core.cost i2 parts
      let most1 ← most + i3
      let wide_enough : Bool ←
        if count >= least
        then
          do
          let i4 ← 2#usize * gap
          let i5 ← core.WHOLE
          let i6 ← core.num.Usize.saturating_mul least i5
          ok (i4 > i6)
        else ok false
      let more1 : Bool ←
        if wide_enough
        then ok false
        else
          if count = 0#usize
          then ok true
          else
            do
            let i4 ← core.Relay.width layoutLayoutInst extHashInst self
            let i5 ← core.WHOLE
            let i6 ← core.num.Usize.saturating_mul i4 i5
            ok (most1 <= i6)
      if more1
      then
        let i4 ← core.cost lacking parts
        let gap1 ← gap + i4
        let (self1, want1) ←
          core.Relay.ask layoutLayoutInst extHashInst self now want r.offer
            salt
        let count1 ← count + 1#usize
        ok (cont (self1, want1, gap1, most1, count1, true))
      else ok (cont (self, want, gap, most1, count, false))
    else ok (done (self, want))
  else ok (done (self, want))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::round]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.round_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (want : core.Want) (order : Slice core.Rank) (salt : bytes.bytes.Bytes)
  (least : Std.Usize) (gap : Std.Usize) (most : Std.Usize) (count : Std.Usize)
  (more : Bool) :
  Result ((core.Relay L H) × core.Want)
  := do
  loop
    (fun (self1, want1, gap1, most1, count1, more1) =>
      core.Relay.round_loop.body layoutLayoutInst extHashInst now order salt
      least self1 want1 gap1 most1 count1 more1)
    (self, want, gap, most, count, more)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::round]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.round
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (want : core.Want) (order : Slice core.Rank) (salt : bytes.bytes.Bytes) :
  Result ((core.Relay L H) × core.Want)
  := do
  let least ← lift (core.num.Usize.saturating_add want.reach 1#usize)
  core.Relay.round_loop layoutLayoutInst extHashInst self now want order salt
    least 0#usize 0#usize 0#usize true

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::search]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.search
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (w : Std.Usize) (want : core.Want) (order : Slice core.Rank)
  (salt : bytes.bytes.Bytes) :
  Result (core.Relay L H)
  := do
  let b ← core.slice.Slice.is_empty order
  let want1 ← if b
              then core.Want.rest want
              else ok want
  let (self1, want2) ←
    core.Relay.round layoutLayoutInst extHashInst self now want1 order salt
  let (_, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
      self1.wants w
  let v := index_mut_back want2
  ok { self1 with wants := v }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::give]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.give
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (w : Std.Usize) (want : core.Want) (k : Std.Usize)
  (message : bytes.bytes.Bytes) :
  Result (core.Relay L H)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let (o1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let v := index_mut_back { o1 with fresh := false }
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
      self.wants w
  let i ← core.bump self.counts.rebuilt
  let v1 := index_mut_back1 { want with offers := v }
  core.Relay.deliver layoutLayoutInst extHashInst
    { self with wants := v1, counts := { self.counts with rebuilt := i } } now
    o.peer message

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::close]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.close_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (given : alloc.vec.Vec (Std.U32 × core.time.Duration))
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let (i, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        core.time.Duration)) given j
    let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdU64 self.step 1#u64
    let self1 ← core.Relay.mark layoutLayoutInst extHashInst self i i1
    ok (cont (iter1, self1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::close]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.close_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (given : alloc.vec.Vec (Std.U32 × core.time.Duration)) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.close_loop.body layoutLayoutInst
      extHashInst given iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::close]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.close
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (w : Std.Usize) :
  Result (core.Relay L H)
  := do
  let (w1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
      self.wants w
  let (given, v) ←
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (Std.U32 ×
      core.time.Duration)) w1.given
  let b ← alloc.vec.Vec.is_empty Global given
  let v1 ←
    if b
    then ok (index_mut_back { w1 with given := v })
    else
      do
      let v2 := index_mut_back { w1 with given := v }
      let (w2, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Want) v2 w
      let v3 := index_mut_back1 { w2 with reach := 0#usize }
      let (w3, index_mut_back2) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Want) v3 w
      ok (index_mut_back2 { w3 with asked := (alloc.vec.Vec.new Std.U32) })
  let i := alloc.vec.Vec.len given
  let self1 ←
    core.Relay.close_loop layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i } { self with wants := v1 } given
  let d ← core.time.Duration.saturating_add now self1.settings.timeout
  let (w2, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
      self1.wants w
  let v2 := index_mut_back1 { w2 with due := (some d) }
  ok { self1 with wants := v2 }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::pursue]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.pursue
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (w : Std.Usize) :
  Result (core.Relay L H)
  := do
  let self1 ← core.Relay.close layoutLayoutInst extHashInst self now w
  let ((salt, secret), self2) ←
    core.Relay.draw layoutLayoutInst extHashInst self1
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
      self2.wants w
  let (w2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
      self2.wants w
  let w3 ← core.Want.new w1.slot
  let (want, w4) := core.mem.replace w2 w3
  let i ← lift (core.option.Option.unwrap_or want.parked 0#usize)
  let i1 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize want.reach i
  let v := index_mut_back w4
  let (survey, self3) ←
    core.Relay.survey layoutLayoutInst extHashInst { self2 with wants := v }
      { want with reach := i1, began := now, parked := none } secret
  let s := alloc.vec.Vec.deref survey.again
  let (self4, want1) ←
    core.Relay.give_again layoutLayoutInst extHashInst self3
      { want with reach := i1, began := now, parked := none } s
  match survey.rebuilt with
  | none =>
    let s1 := alloc.vec.Vec.deref survey.order
    core.Relay.search layoutLayoutInst extHashInst self4 now w want1 s1 salt
  | some p =>
    let (k, message) := p
    core.Relay.give layoutLayoutInst extHashInst self4 now w want1 k message

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::real::{impl core::ops::function::FnMut<(&'_ &'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::real::{closure}<'_0, '_1, L, H>}::call_mut]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool.call_mut
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.real.closure L H) (tupled_args : core.Offer) :
  Result (Bool × (core.Relay.real.closure L H))
  := do
  let (d, d1) := c
  let b ← core.Offer.live tupled_args d d1
  ok (b, c)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::real::{impl core::ops::function::FnOnce<(&'_ &'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::real::{closure}<'_0, '_1, L, H>}::call_once]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.real.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedOfferBool.call_once
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (c : core.Relay.real.closure L H) (o : core.Offer) :
  Result Bool
  := do
  let (b, _) ←
    core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool.call_mut
      layoutLayoutInst extHashInst c o
  ok b

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::real::{impl core::ops::function::FnOnce<(&'_ &'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::real::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.real.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnOnce (core.Relay.real.closure L H)
  core.Offer Bool := {
  call_once :=
    core.Relay.real.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedOfferBool.call_once
    layoutLayoutInst extHashInst
}

/-- Trait implementation: [chain_relay::core::{chain_relay::core::Relay<L, H>}::real::{impl core::ops::function::FnMut<(&'_ &'_ chain_relay::core::Offer,), bool> for chain_relay::core::{chain_relay::core::Relay<L, H>[TraitClause0, TraitClause1]}::real::{closure}<'_0, '_1, L, H>}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) : core.ops.function.FnMut (core.Relay.real.closure L H)
  core.Offer Bool := {
  FnOnceInst :=
    core.Relay.real.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSharedOfferBool
    layoutLayoutInst extHashInst
  call_mut :=
    core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool.call_mut
    layoutLayoutInst extHashInst
}

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::real]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.real
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (want : core.Want) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref want.offers
  let i ← core.slice.Slice.iter s
  let f ←
    core.iter.traits.iterator.Iterator.filter.default
      (core.iter.traits.iterator.IteratorSliceIter core.Offer)
      (core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool
      layoutLayoutInst extHashInst) i (now, self.settings.keep)
  let i1 ←
    core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.count
      (core.iter.traits.iterator.IteratorSliceIter core.Offer)
      (core.Relay.real.closure.Insts.CoreOpsFunctionFnMutTupleSharedSharedOfferBool
      layoutLayoutInst extHashInst) f
  let i2 ← core.Relay.faults layoutLayoutInst extHashInst self
  ok (i1 > i2)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::better]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.better_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (s : core.Settings) (t : L) (i : Std.U64) (i1 : Std.Usize)
  (o : Option Std.U32) (i2 : Std.Usize) (a : Array Std.U8 32#usize)
  (o1 : Option Std.U64) (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64)
  (i4 : Std.U64) (o2 : Option core.time.Duration)
  (v1 : alloc.vec.Vec core.Kept) (v2 : alloc.vec.Vec core.Waiting)
  (i5 : Std.U64) (d : core.time.Duration) (i6 : Std.U64) (i7 : Std.U64)
  (v3 : alloc.vec.Vec core.Want) (v4 : alloc.vec.Vec core.PeerState)
  (i8 : Std.U64) (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (now : core.time.Duration)
  (slot : wire.Slot) (iter : core.ops.range.Range Std.Usize)
  (best : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done best)
  | some other =>
    let want ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v3
        other
    let b ← wire.Slot.covers want.slot slot
    if b
    then
      let b1 ← alloc.vec.Vec.is_empty Global want.given
      if b1
      then
        let b2 ←
          core.Relay.real layoutLayoutInst extHashInst
            {
              settings := s,
              layout := t,
              epoch := i,
              n := i1,
              me := o,
              payload := i2,
              seed := a,
              finalized := o1,
              held := v,
              reached := i3,
              owed := i4,
              replay := o2,
              kept := v1,
              waiting := v2,
              earned := i5,
              free_at := d,
              cycle := i6,
              outer := i7,
              wants := v3,
              peers := v4,
              step := i8,
              turn := o3,
              goals := p,
              actions := v5,
              counts := c,
              hasher := pd
            } now want
        if b2
        then ok (cont (iter1, o4))
        else ok (cont (iter1, best))
      else ok (cont (iter1, o4))
    else ok (cont (iter1, best))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::better]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.better_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (s : core.Settings)
  (t : L) (i : Std.U64) (i1 : Std.Usize) (o : Option Std.U32) (i2 : Std.Usize)
  (a : Array Std.U8 32#usize) (o1 : Option Std.U64)
  (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64) (i4 : Std.U64)
  (o2 : Option core.time.Duration) (v1 : alloc.vec.Vec core.Kept)
  (v2 : alloc.vec.Vec core.Waiting) (i5 : Std.U64) (d : core.time.Duration)
  (i6 : Std.U64) (i7 : Std.U64) (v3 : alloc.vec.Vec core.Want)
  (v4 : alloc.vec.Vec core.PeerState) (i8 : Std.U64)
  (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (now : core.time.Duration)
  (slot : wire.Slot) (best : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, best1) => core.Relay.better_loop.body layoutLayoutInst
      extHashInst s t i i1 o i2 a o1 v i3 i4 o2 v1 v2 i5 d i6 i7 v3 v4 i8 o3 p
      v5 c pd now slot iter1 best1)
    (iter, best)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::better]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.better
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (w : Std.Usize) :
  Result (Option Std.Usize)
  := do
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
      self.wants w
  let i ← w + 1#usize
  let i1 := alloc.vec.Vec.len self.wants
  core.Relay.better_loop layoutLayoutInst extHashInst
    { start := i, «end» := i1 } self.settings self.layout self.epoch 
    self.n self.me self.payload self.seed self.finalized self.held self.reached
    self.owed self.replay self.kept self.waiting self.earned self.free_at
    self.cycle self.outer self.wants self.peers self.step self.turn self.goals
    self.actions self.counts self.hasher now w1.slot none

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::park]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.park
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (w : Std.Usize) :
  Result (Bool × (core.Relay L H))
  := do
  let o ← core.Relay.better layoutLayoutInst extHashInst self now w
  match o with
  | none => ok (false, self)
  | some other =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let real ← core.Relay.real layoutLayoutInst extHashInst self now w1
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let w3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let b ← alloc.vec.Vec.is_empty Global w3.given
    let handed ← if b
                 then ok w2.reach
                 else ok 0#usize
    let w4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants other
    let b1 ← alloc.vec.Vec.is_empty Global w4.given
    if b1
    then
      if real
      then
        let w5 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
            self.wants other
        let v ←
          if w5.reach <= handed
          then
            do
            let (w6, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                core.Want) self.wants other
            let v1 := index_mut_back { w6 with reach := handed }
            let (w7, index_mut_back1) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                core.Want) v1 other
            ok (index_mut_back1 { w7 with due := (some now) })
          else ok self.wants
        let w6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
            v other
        let self1 ←
          core.Relay.close layoutLayoutInst extHashInst
            { self with wants := v } now w
        let (w7, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            core.Want) self1.wants w
        let v1 := index_mut_back { w7 with parked := (some w6.reach) }
        ok (true, { self1 with wants := v1 })
      else
        if w2.reach > 0#usize
        then ok (false, self)
        else
          let w5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              core.Want) self.wants other
          let self1 ← core.Relay.close layoutLayoutInst extHashInst self now w
          let (w6, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              core.Want) self1.wants w
          let v := index_mut_back { w6 with parked := (some w5.reach) }
          ok (true, { self1 with wants := v })
    else
      let w5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          self.wants other
      let self1 ← core.Relay.close layoutLayoutInst extHashInst self now w
      let (w6, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Want) self1.wants w
      let v := index_mut_back { w6 with parked := (some w5.reach) }
      ok (true, { self1 with wants := v })

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::due]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.due_loop.body
  (v : alloc.vec.Vec core.Want) (now : core.time.Duration)
  (iter : core.ops.range.Range Std.Usize) (due : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done due)
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v w
    let b ← core.Want.is_due w1 now
    if b
    then let due1 ← alloc.vec.Vec.push due w
         ok (cont (iter1, due1))
    else ok (cont (iter1, due))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::due]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.due_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec core.Want)
  (now : core.time.Duration) (due : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, due1) => core.Relay.due_loop.body v now iter1 due1)
    (iter, due)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::due]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.due
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.wants
  core.Relay.due_loop { start := 0#usize, «end» := i } self.wants now
    (alloc.vec.Vec.new Std.Usize)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::park_due]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.park_due_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (due : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (parked : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H) ×
    (alloc.vec.Vec Std.Usize)) ((alloc.vec.Vec Std.Usize) × (core.Relay L H)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parked, self))
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) due
        j
    let (b, self1) ← core.Relay.park layoutLayoutInst extHashInst self now i
    if b
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          due j
      let parked1 ← alloc.vec.Vec.push parked i1
      ok (cont (iter1, self1, parked1))
    else ok (cont (iter1, self1, parked))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::park_due]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.park_due_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (now : core.time.Duration) (due : alloc.vec.Vec Std.Usize)
  (parked : alloc.vec.Vec Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × (core.Relay L H))
  := do
  loop
    (fun (iter1, self1, parked1) => core.Relay.park_due_loop.body
      layoutLayoutInst extHashInst now due iter1 self1 parked1)
    (iter, self, parked)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::park_due]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.park_due
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result ((alloc.vec.Vec Std.Usize) × (core.Relay L H))
  := do
  let due ← core.Relay.due layoutLayoutInst extHashInst self now
  let i := alloc.vec.Vec.len due
  core.Relay.park_due_loop layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } self now due (alloc.vec.Vec.new Std.Usize)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_late]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.mark_late_loop0_loop0.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        w1.offers k
    let b ← core.Offer.late o1 now self.settings.timeout
    if b
    then
      let (w2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Want) self.wants w
      let (o2, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          core.Offer) w2.offers k
      let v := index_mut_back1 { o2 with running := false }
      let v1 := index_mut_back { w2 with offers := v }
      let w3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
          v1 w
      let o3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
          w3.offers k
      let self1 ←
        core.Relay.mark layoutLayoutInst extHashInst { self with wants := v1 }
          o3.peer self.step
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_late]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.mark_late_loop0_loop0
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (now : core.time.Duration) (w : Std.Usize) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.mark_late_loop0_loop0.body
      layoutLayoutInst extHashInst now w iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_late]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.mark_late_loop0.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some w =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
        self.wants w
    let i := alloc.vec.Vec.len w1.offers
    let self1 ←
      core.Relay.mark_late_loop0_loop0 layoutLayoutInst extHashInst
        { start := 0#usize, «end» := i } self now w
    ok (cont (iter1, self1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_late]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.mark_late_loop0
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.mark_late_loop0.body layoutLayoutInst
      extHashInst now iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_late]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.mark_late
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  let i := alloc.vec.Vec.len self.wants
  core.Relay.mark_late_loop0 layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } self now

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::ask_in_turn]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.ask_in_turn
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (second : Bool) (w : Std.Usize) (k : Std.Usize) :
  Result (core.Relay L H)
  := do
  let ((salt, _), self1) ← core.Relay.draw layoutLayoutInst extHashInst self
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
      self1.wants w
  let (w2, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
      self1.wants w
  let w3 ← core.Want.new w1.slot
  let (want, w4) := core.mem.replace w2 w3
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
      want.offers k
  let peer ← lift (UScalar.cast .Usize o.peer)
  let asked ← alloc.vec.CloneVec.clone core.clone.CloneU32 want.asked
  let v := index_mut_back w4
  let (self2, want1) ←
    core.Relay.ask layoutLayoutInst extHashInst { self1 with wants := v } now
      want k salt
  let b := core.option.Option.is_none want1.due
  let (self3, o1) ←
    if b
    then
      do
      let d ← core.time.Duration.saturating_add now self2.settings.timeout
      ok (self2, some d)
    else ok (self2, want1.due)
  let (_, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice core.Want)
      self3.wants w
  let ps ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.PeerState)
      self3.peers peer
  let (v1, i, i1) ←
    if second
    then
      let (i2, _) := ps.turned
      let v2 :=
        index_mut_back1 { want1 with due := o1, reach := want.reach, asked }
      ok (v2, i2, self3.step)
    else
      let (_, i2) := ps.turned
      let v2 :=
        index_mut_back1 { want1 with due := o1, reach := want.reach, asked }
      ok (v2, self3.step, i2)
  let (ps1, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      core.PeerState) self3.peers peer
  let v2 := index_mut_back2 { ps1 with turned := (i, i1) }
  ok { self3 with wants := v1, peers := v2 }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::above]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.above
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (slot : wire.Slot) :
  Result Bool
  := do
  let b ← alloc.vec.Vec.is_empty Global self.held
  if b
  then ok true
  else
    let i := alloc.vec.Vec.len self.held
    let i1 ← i - 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice wire.Slot)
        self.held i1
    wire.Slot.below s slot

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::short]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.short
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (second : Bool) (peer : Std.U32) :
  Result Bool
  := do
  let (v, v1, s) ←
    if second
    then
      let (v2, v3) := self.goals
      let s1 := alloc.vec.Vec.deref v3
      ok (v2, v3, s1)
    else
      let (v2, v3) := self.goals
      let s1 := alloc.vec.Vec.deref v2
      ok (v2, v3, s1)
  let o ← core.noted s peer
  match o with
  | none => ok false
  | some goal =>
    let b ←
      core.Relay.holds layoutLayoutInst extHashInst
        { self with goals := (v, v1) } goal
    if b
    then ok false
    else
      if second
      then ok true
      else
        core.Relay.above layoutLayoutInst extHashInst
          { self with goals := (v, v1) } goal

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::scan_slot]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.scan_slot_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (s : core.Settings) (t : L) (i : Std.U64) (i1 : Std.Usize)
  (o : Option Std.U32) (i2 : Std.Usize) (a : Array Std.U8 32#usize)
  (o1 : Option Std.U64) (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64)
  (i4 : Std.U64) (o2 : Option core.time.Duration)
  (v1 : alloc.vec.Vec core.Kept) (v2 : alloc.vec.Vec core.Waiting)
  (i5 : Std.U64) (d : core.time.Duration) (i6 : Std.U64) (i7 : Std.U64)
  (v3 : alloc.vec.Vec core.Want) (v4 : alloc.vec.Vec core.PeerState)
  (i8 : Std.U64) (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (w : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (second : Bool) (waits : Bool)
  (turn : core.Turn) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × Bool ×
    core.Turn) core.Turn)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done turn)
  | some k =>
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v3
        w
    let offer ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Offer)
        w1.offers k
    let i9 ← lift (UScalar.cast .Usize offer.peer)
    let peer ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        core.PeerState) v4 i9
    if offer.fresh
    then
      if peer.blocked
      then ok (cont (iter1, second, waits, turn))
      else
        if offer.running
        then ok (cont (iter1, second, waits, { turn with fresh := true }))
        else
          let s1 := alloc.vec.Vec.deref turn.met
          let o5 ← core.noted s1 offer.peer
          let b := core.option.Option.is_none o5
          if b
          then
            let w2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                core.Want) v3 w
            let v6 ← alloc.vec.Vec.push turn.met (offer.peer, w2.slot)
            if waits
            then
              ok (cont (iter1, second, true,
                { turn with fresh := true, met := v6 }))
            else
              let b1 ←
                core.Relay.short layoutLayoutInst extHashInst
                  {
                    settings := s,
                    layout := t,
                    epoch := i,
                    n := i1,
                    me := o,
                    payload := i2,
                    seed := a,
                    finalized := o1,
                    held := v,
                    reached := i3,
                    owed := i4,
                    replay := o2,
                    kept := v1,
                    waiting := v2,
                    earned := i5,
                    free_at := d,
                    cycle := i6,
                    outer := i7,
                    wants := v3,
                    peers := v4,
                    step := i8,
                    turn := o3,
                    goals := p,
                    actions := v5,
                    counts := c,
                    hasher := pd
                  } second offer.peer
              if b1
              then
                if second
                then
                  let (_, i10) := peer.turned
                  let turn1 ←
                    core.Turn.meet { turn with fresh := true, met := v6 } i10 w
                      k
                  ok (cont (iter1, true, false, turn1))
                else
                  let (i10, _) := peer.turned
                  let turn1 ←
                    core.Turn.meet { turn with fresh := true, met := v6 } i10 w
                      k
                  ok (cont (iter1, false, false, turn1))
              else
                ok (cont (iter1, second, false,
                  { turn with fresh := true, met := v6 }))
          else ok (cont (iter1, second, waits, { turn with fresh := true }))
    else ok (cont (iter1, second, waits, turn))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::scan_slot]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.scan_slot_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (s : core.Settings)
  (t : L) (i : Std.U64) (i1 : Std.Usize) (o : Option Std.U32) (i2 : Std.Usize)
  (a : Array Std.U8 32#usize) (o1 : Option Std.U64)
  (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64) (i4 : Std.U64)
  (o2 : Option core.time.Duration) (v1 : alloc.vec.Vec core.Kept)
  (v2 : alloc.vec.Vec core.Waiting) (i5 : Std.U64) (d : core.time.Duration)
  (i6 : Std.U64) (i7 : Std.U64) (v3 : alloc.vec.Vec core.Want)
  (v4 : alloc.vec.Vec core.PeerState) (i8 : Std.U64)
  (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (second : Bool) (w : Std.Usize)
  (waits : Bool) (turn : core.Turn) :
  Result core.Turn
  := do
  loop
    (fun (iter1, second1, waits1, turn1) => core.Relay.scan_slot_loop.body
      layoutLayoutInst extHashInst s t i i1 o i2 a o1 v i3 i4 o2 v1 v2 i5 d i6
      i7 v3 v4 i8 o3 p v5 c pd w iter1 second1 waits1 turn1)
    (iter, second, waits, turn)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::scan_slot]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.scan_slot
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (second : Bool) (w : Std.Usize)
  (waits : Bool) (turn : core.Turn) :
  Result core.Turn
  := do
  let w1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
      self.wants w
  let i := alloc.vec.Vec.len w1.offers
  core.Relay.scan_slot_loop layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } self.settings self.layout self.epoch
    self.n self.me self.payload self.seed self.finalized self.held self.reached
    self.owed self.replay self.kept self.waiting self.earned self.free_at
    self.cycle self.outer self.wants self.peers self.step self.turn self.goals
    self.actions self.counts self.hasher second w waits turn

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::scan]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.scan_loop.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (s : core.Settings) (t : L) (i : Std.U64) (i1 : Std.Usize)
  (o : Option Std.U32) (i2 : Std.Usize) (a : Array Std.U8 32#usize)
  (o1 : Option Std.U64) (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64)
  (i4 : Std.U64) (o2 : Option core.time.Duration)
  (v1 : alloc.vec.Vec core.Kept) (v2 : alloc.vec.Vec core.Waiting)
  (i5 : Std.U64) (d : core.time.Duration) (i6 : Std.U64) (i7 : Std.U64)
  (v3 : alloc.vec.Vec core.Want) (v4 : alloc.vec.Vec core.PeerState)
  (i8 : Std.U64) (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (second : Bool)
  (iter : core.ops.range.Range Std.Usize) (turn : core.Turn) (covered : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × core.Turn × Bool)
    core.Turn)
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done turn)
  | some j =>
    let i9 := alloc.vec.Vec.len v3
    let i10 ← i9 - 1#usize
    let w ← i10 - j
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v3
        w
    let b ← alloc.vec.Vec.is_empty Global w1.given
    let w2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want) v3
        w
    let closes ←
      wire.Kind.Insts.CoreCmpPartialEqKind.eq w2.slot.kind wire.Kind.Finalize
    let (iter2, given, covered1) ←
      if covered
      then ok (iter1, ¬ b, true)
      else
        do
        let (b1, b2) ← if ¬ b
                       then ok (true, closes)
                       else ok (false, false)
        ok (iter1, b1, b2)
    let inside ←
      if second
      then ok closes
      else
        do
        let w3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice core.Want)
            v3 w
        core.Relay.above layoutLayoutInst extHashInst
          {
            settings := s,
            layout := t,
            epoch := i,
            n := i1,
            me := o,
            payload := i2,
            seed := a,
            finalized := o1,
            held := v,
            reached := i3,
            owed := i4,
            replay := o2,
            kept := v1,
            waiting := v2,
            earned := i5,
            free_at := d,
            cycle := i6,
            outer := i7,
            wants := v3,
            peers := v4,
            step := i8,
            turn := o3,
            goals := p,
            actions := v5,
            counts := c,
            hasher := pd
          } w3.slot
    if inside
    then
      let covered2 ← if given
                     then ok true
                     else ok covered1
      let turn1 ←
        core.Relay.scan_slot layoutLayoutInst extHashInst
          {
            settings := s,
            layout := t,
            epoch := i,
            n := i1,
            me := o,
            payload := i2,
            seed := a,
            finalized := o1,
            held := v,
            reached := i3,
            owed := i4,
            replay := o2,
            kept := v1,
            waiting := v2,
            earned := i5,
            free_at := d,
            cycle := i6,
            outer := i7,
            wants := v3,
            peers := v4,
            step := i8,
            turn := o3,
            goals := p,
            actions := v5,
            counts := c,
            hasher := pd
          } second w covered2 turn
      ok (cont (iter2, turn1, covered1))
    else ok (cont (iter2, turn, covered1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::scan]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.scan_loop
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (s : core.Settings)
  (t : L) (i : Std.U64) (i1 : Std.Usize) (o : Option Std.U32) (i2 : Std.Usize)
  (a : Array Std.U8 32#usize) (o1 : Option Std.U64)
  (v : alloc.vec.Vec wire.Slot) (i3 : Std.U64) (i4 : Std.U64)
  (o2 : Option core.time.Duration) (v1 : alloc.vec.Vec core.Kept)
  (v2 : alloc.vec.Vec core.Waiting) (i5 : Std.U64) (d : core.time.Duration)
  (i6 : Std.U64) (i7 : Std.U64) (v3 : alloc.vec.Vec core.Want)
  (v4 : alloc.vec.Vec core.PeerState) (i8 : Std.U64)
  (o3 : Option core.time.Duration)
  (p : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
  wire.Slot)))) (v5 : alloc.vec.Vec core.Action) (c : core.Counts)
  (pd : core.marker.PhantomData H) (second : Bool) (turn : core.Turn)
  (covered : Bool) :
  Result core.Turn
  := do
  loop
    (fun (iter1, turn1, covered1) => core.Relay.scan_loop.body layoutLayoutInst
      extHashInst s t i i1 o i2 a o1 v i3 i4 o2 v1 v2 i5 d i6 i7 v3 v4 i8 o3 p
      v5 c pd second iter1 turn1 covered1)
    (iter, turn, covered)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::scan]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.scan
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (second : Bool) :
  Result core.Turn
  := do
  let i := alloc.vec.Vec.len self.wants
  core.Relay.scan_loop layoutLayoutInst extHashInst
    { start := 0#usize, «end» := i } self.settings self.layout self.epoch
    self.n self.me self.payload self.seed self.finalized self.held self.reached
    self.owed self.replay self.kept self.waiting self.earned self.free_at
    self.cycle self.outer self.wants self.peers self.step self.turn self.goals
    self.actions self.counts self.hasher second
    {
      fresh := false,
      met := (alloc.vec.Vec.new (Std.U32 × wire.Slot)),
      first := none
    } false

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::half_turn]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.half_turn
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration)
  (second : Bool) :
  Result (core.Turn × (core.Relay L H))
  := do
  let turn ← core.Relay.scan layoutLayoutInst extHashInst self second
  match turn.first with
  | none => ok (turn, self)
  | some t =>
    let (_, w, k) := t
    let self1 ←
      core.Relay.ask_in_turn layoutLayoutInst extHashInst self now second w k
    ok (turn, self1)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::take_turn]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.take_turn
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  let (high, self1) ←
    core.Relay.half_turn layoutLayoutInst extHashInst self now false
  let (closing, self2) ←
    core.Relay.half_turn layoutLayoutInst extHashInst self1 now true
  let (closing1, more) ←
    if high.fresh
    then ok (closing, true)
    else ok (closing, closing.fresh)
  if more
  then
    let d ← core.time.Duration.saturating_add now self2.settings.timeout
    ok { self2 with turn := (some d), goals := (high.met, closing1.met) }
  else ok { self2 with turn := none, goals := (high.met, closing1.met) }

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::tick]: loop body 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.tick_loop0.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (due : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) due
        j
    let self1 ← core.Relay.pursue layoutLayoutInst extHashInst self now i
    ok (cont (iter1, self1))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::tick]: loop 0:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.tick_loop0
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (now : core.time.Duration) (due : alloc.vec.Vec Std.Usize) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.tick_loop0.body layoutLayoutInst
      extHashInst now due iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::tick]: loop body 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop_body]
def _root_.chain_relay.core.Relay.tick_loop1.body
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (now : core.time.Duration) (parked : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (core.Relay L H))
    (core.Relay L H))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        parked j
    let o1 ← core.Relay.better layoutLayoutInst extHashInst self now i
    let b := core.option.Option.is_none o1
    if b
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          parked j
      let self1 ← core.Relay.pursue layoutLayoutInst extHashInst self now i1
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::tick]: loop 1:
    Source: 'relay/src/core.rs' -/
@[rust_loop]
def _root_.chain_relay.core.Relay.tick_loop1
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (iter : core.ops.range.Range Std.Usize) (self : core.Relay L H)
  (now : core.time.Duration) (parked : alloc.vec.Vec Std.Usize) :
  Result (core.Relay L H)
  := do
  loop
    (fun (iter1, self1) => core.Relay.tick_loop1.body layoutLayoutInst
      extHashInst now parked iter1 self1)
    (iter, self)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::tick]:
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.tick
  {L : Type} {H : Type} (layoutLayoutInst : layout.Layout L) (extHashInst :
  ext.Hash H) (self : core.Relay L H) (now : core.time.Duration) :
  Result (core.Relay L H)
  := do
  let v ← core.Relay.due layoutLayoutInst extHashInst self now
  let b ← alloc.vec.Vec.is_empty Global v
  let self1 ←
    if b
    then ok self
    else core.Relay.mark_late layoutLayoutInst extHashInst self now
  let (parked, self2) ←
    core.Relay.park_due layoutLayoutInst extHashInst self1 now
  let due ← core.Relay.due layoutLayoutInst extHashInst self2 now
  let i := alloc.vec.Vec.len due
  let self3 ←
    core.Relay.tick_loop0 layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i } self2 now due
  let i1 := alloc.vec.Vec.len parked
  let self4 ←
    core.Relay.tick_loop1 layoutLayoutInst extHashInst
      { start := 0#usize, «end» := i1 } self3 now parked
  let self5 ←
    match self4.turn with
    | none => ok self4
    | some «at» =>
      do
      let b1 ←
        core.cmp.PartialOrd.le.trait_default
          core.time.Duration.Insts.CoreCmpPartialOrdDuration «at» now
      if b1
      then core.Relay.take_turn layoutLayoutInst extHashInst self4 now
      else ok self4
  let self6 ←
    match self5.replay with
    | none => ok self5
    | some «at» =>
      do
      let b1 ←
        core.cmp.PartialOrd.le.trait_default
          core.time.Duration.Insts.CoreCmpPartialOrdDuration «at» now
      if b1
      then core.Relay.impl.replay layoutLayoutInst extHashInst self5
      else ok self5
  let self7 ← core.Relay.expire layoutLayoutInst extHashInst self6 now
  core.Relay.serve layoutLayoutInst extHashInst self7 now

end chain_relay
