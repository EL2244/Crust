-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
import Rust.ChainRelay.Funs.CoreSrcOpsRange
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

variable [X : Ext]

/-- [chain_relay::wire::pack]: loop body 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop_body]
def _root_.chain_relay.wire.pack_loop.body
  (bits : Slice Bool) (iter : core.ops.range.Range Std.Usize) (byte : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done byte)
  | some i =>
    let b ← Slice.index_usize bits i
    let i1 ← lift (core.convert.num.FromU8Bool.from b)
    let i2 ← i1 <<< i
    let byte1 ← byte + i2
    ok (cont (iter1, byte1))

/-- [chain_relay::wire::pack]: loop 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop]
def _root_.chain_relay.wire.pack_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Slice Bool) (byte : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, byte1) => wire.pack_loop.body bits iter1 byte1)
    (iter, byte)

/-- [chain_relay::wire::pack]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.pack (bits : Slice Bool) : Result Std.U8 := do
  let i := Slice.len bits
  let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i 8#usize
  wire.pack_loop { start := 0#usize, «end» := i1 } bits 0#u8

/-- [chain_relay::wire::write_bits]: loop body 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop_body]
def _root_.chain_relay.wire.write_bits_loop.body
  (bits : Slice Bool) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← 8#usize * k
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Bool) bits
        { start := i }
    let i1 ← wire.pack s
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [chain_relay::wire::write_bits]: loop 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop]
def _root_.chain_relay.wire.write_bits_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (bits : Slice Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => wire.write_bits_loop.body bits iter1 out1)
    (iter, out)

/-- [chain_relay::wire::write_bits]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.write_bits
  (out : alloc.vec.Vec Std.U8) (bits : Slice Bool) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len bits
  let i1 ← core.num.Usize.div_ceil i 8#usize
  wire.write_bits_loop { start := 0#usize, «end» := i1 } out bits

/-- [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Kind> for chain_relay::wire::Kind}::eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : wire.Kind) (other : wire.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Slot> for chain_relay::wire::Slot}::eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Slot.Insts.CoreCmpPartialEqSlot.eq
  (self : wire.Slot) (other : wire.Slot) : Result Bool := do
  if self.view = other.view
  then wire.Kind.Insts.CoreCmpPartialEqKind.eq self.kind other.kind
  else ok false

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Slot> for chain_relay::wire::Slot}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
impl_def wire.Slot.Insts.CoreCmpPartialEqSlot : core.cmp.PartialEq wire.Slot
  wire.Slot := {
  eq := wire.Slot.Insts.CoreCmpPartialEqSlot.eq
  ne := core.cmp.PartialEq.ne.trait_default
    wire.Slot.Insts.CoreCmpPartialEqSlot
}

/-- [chain_relay::wire::{chain_relay::wire::Slot}::covers]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Slot.covers (self : wire.Slot) (other : wire.Slot) : Result Bool := do
  let b ← wire.Slot.Insts.CoreCmpPartialEqSlot.eq self other
  if b
  then ok true
  else
    let b1 ←
      wire.Kind.Insts.CoreCmpPartialEqKind.eq self.kind wire.Kind.Finalize
    if b1
    then ok (self.view >= other.view)
    else ok false

/-- [chain_relay::wire::{chain_relay::wire::Slot}::below]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Slot.below (self : wire.Slot) (other : wire.Slot) : Result Bool := do
  if self.view < other.view
  then ok true
  else
    if self.view = other.view
    then
      let i := read_discriminant self.kind
      let i1 ← lift (IScalar.hcast .U8 i)
      let i2 := read_discriminant other.kind
      let i3 ← lift (IScalar.hcast .U8 i2)
      ok (i1 < i3)
    else ok false

/-- [chain_relay::wire::PRINT]
    Source: 'relay/src/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.wire.PRINT : Std.Usize := 8#usize

/-- [chain_relay::wire::SALT]
    Source: 'relay/src/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.wire.SALT : Std.Usize := 16#usize

/-- [chain_relay::wire::sevens]: loop body 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop_body]
def _root_.chain_relay.wire.sevens_loop.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (value : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let i1 ← Slice.index_usize bytes1 i
    let i2 ← lift (i1 &&& 127#u8)
    let i3 ← lift (core.convert.num.FromU64U8.from i2)
    let i4 ← 7#usize * i
    let i5 ← i3 <<< i4
    let value1 ← value + i5
    ok (cont (iter1, value1))

/-- [chain_relay::wire::sevens]: loop 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop]
def _root_.chain_relay.wire.sevens_loop
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (value : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, value1) => wire.sevens_loop.body bytes1 iter1 value1)
    (iter, value)

/-- [chain_relay::wire::sevens]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.sevens (bytes1 : Slice Std.U8) : Result Std.U64 := do
  let i := Slice.len bytes1
  wire.sevens_loop { start := 0#usize, «end» := i } bytes1 0#u64

/-- [chain_relay::wire::read_varint::{impl core::ops::function::FnMut<(&'_ u8,), bool> for chain_relay::wire::read_varint::{closure}}::call_mut]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.read_varint.closure.Insts.CoreOpsFunctionFnMutTupleSharedU8Bool.call_mut
  (c : wire.read_varint.closure) (tupled_args : Std.U8) :
  Result (Bool × wire.read_varint.closure)
  := do
  ok (decide (tupled_args < 128#u8), c)

/-- [chain_relay::wire::read_varint::{impl core::ops::function::FnOnce<(&'_ u8,), bool> for chain_relay::wire::read_varint::{closure}}::call_once]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.read_varint.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU8Bool.call_once
  (c : wire.read_varint.closure) (i : Std.U8) : Result Bool := do
  let (b, _) ←
    wire.read_varint.closure.Insts.CoreOpsFunctionFnMutTupleSharedU8Bool.call_mut
      c i
  ok b

/-- Trait implementation: [chain_relay::wire::read_varint::{impl core::ops::function::FnOnce<(&'_ u8,), bool> for chain_relay::wire::read_varint::{closure}}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.read_varint.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU8Bool :
  core.ops.function.FnOnce wire.read_varint.closure Std.U8 Bool := {
  call_once :=
    wire.read_varint.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU8Bool.call_once
}

/-- Trait implementation: [chain_relay::wire::read_varint::{impl core::ops::function::FnMut<(&'_ u8,), bool> for chain_relay::wire::read_varint::{closure}}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.read_varint.closure.Insts.CoreOpsFunctionFnMutTupleSharedU8Bool :
  core.ops.function.FnMut wire.read_varint.closure Std.U8 Bool := {
  FnOnceInst :=
    wire.read_varint.closure.Insts.CoreOpsFunctionFnOnceTupleSharedU8Bool
  call_mut :=
    wire.read_varint.closure.Insts.CoreOpsFunctionFnMutTupleSharedU8Bool.call_mut
}

/-- [chain_relay::wire::read_varint]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.read_varint
  (bytes1 : Slice Std.U8) («at» : Std.Usize) :
  Result (Option (Std.U64 × Std.Usize))
  := do
  let o ←
    core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U8) bytes1 { start := «at» }
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len val
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i 10#usize
    let rest ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) val
        { «end» := i1 }
    let i2 ← core.slice.Slice.iter rest
    let (o1, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.position
        wire.read_varint.closure.Insts.CoreOpsFunctionFnMutTupleSharedU8Bool i2
        ()
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      if val1 > 0#usize
      then
        let i3 ← Slice.index_usize rest val1
        if i3 = 0#u8
        then ok none
        else
          if val1 = 9#usize
          then
            let i4 ← Slice.index_usize rest val1
            if i4 > 1#u8
            then ok none
            else
              let i5 ← val1 + 1#usize
              let s ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
                  { «end» := i5 }
              let i6 ← wire.sevens s
              let i7 ← «at» + val1
              let i8 ← i7 + 1#usize
              ok (some (i6, i8))
          else
            let i4 ← val1 + 1#usize
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
                { «end» := i4 }
            let i5 ← wire.sevens s
            let i6 ← «at» + val1
            let i7 ← i6 + 1#usize
            ok (some (i5, i7))
      else
        if val1 = 9#usize
        then
          let i3 ← Slice.index_usize rest val1
          if i3 > 1#u8
          then ok none
          else
            let i4 ← val1 + 1#usize
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
                { «end» := i4 }
            let i5 ← wire.sevens s
            let i6 ← «at» + val1
            let i7 ← i6 + 1#usize
            ok (some (i5, i7))
        else
          let i3 ← val1 + 1#usize
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) rest
              { «end» := i3 }
          let i4 ← wire.sevens s
          let i5 ← «at» + val1
          let i6 ← i5 + 1#usize
          ok (some (i4, i6))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.U64 × Std.Usize) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Std.U64 × Std.Usize) residual

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Kind> for chain_relay::wire::Kind}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
impl_def wire.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq wire.Kind
  wire.Kind := {
  eq := wire.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    wire.Kind.Insts.CoreCmpPartialEqKind
}

/-- [chain_relay::wire::read_subject]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.read_subject
  (bytes1 : Slice Std.U8) (payload : Std.Usize) :
  Result (Option wire.Subject)
  := do
  let o ← core.slice.Slice.first bytes1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | 0#uscalar =>
      let o1 ← wire.read_varint bytes1 1#usize
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (epoch, «at») := val1
        let o2 ← wire.read_varint bytes1 «at»
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (view, len) := val2
          let b ←
            core.cmp.PartialEq.ne.trait_default
              wire.Kind.Insts.CoreCmpPartialEqKind wire.Kind.Notarize
              wire.Kind.Nullify
          if b
          then
            let o3 ← wire.read_varint bytes1 len
            let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (_, i) := val3
              let o4 ← lift (Usize.checked_add i payload)
              let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i1 := Slice.len bytes1
                core.bool.Bool.then_some (val4 <= i1)
                  ({
                     epoch,
                     slot := { view, kind := wire.Kind.Notarize },
                     len := val4
                   } : wire.Subject)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  wire.Subject residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                wire.Subject residual
          else
            let i := Slice.len bytes1
            core.bool.Bool.then_some (len <= i)
              ({ epoch, slot := { view, kind := wire.Kind.Notarize }, len } :
              wire.Subject)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            wire.Subject residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          wire.Subject residual
    | 1#uscalar =>
      let o1 ← wire.read_varint bytes1 1#usize
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (epoch, «at») := val1
        let o2 ← wire.read_varint bytes1 «at»
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (view, len) := val2
          let b ←
            core.cmp.PartialEq.ne.trait_default
              wire.Kind.Insts.CoreCmpPartialEqKind wire.Kind.Nullify
              wire.Kind.Nullify
          if b
          then
            let o3 ← wire.read_varint bytes1 len
            let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (_, i) := val3
              let o4 ← lift (Usize.checked_add i payload)
              let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i1 := Slice.len bytes1
                core.bool.Bool.then_some (val4 <= i1)
                  ({
                     epoch,
                     slot := { view, kind := wire.Kind.Nullify },
                     len := val4
                   } : wire.Subject)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  wire.Subject residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                wire.Subject residual
          else
            let i := Slice.len bytes1
            core.bool.Bool.then_some (len <= i)
              ({ epoch, slot := { view, kind := wire.Kind.Nullify }, len } :
              wire.Subject)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            wire.Subject residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          wire.Subject residual
    | 2#uscalar =>
      let o1 ← wire.read_varint bytes1 1#usize
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (epoch, «at») := val1
        let o2 ← wire.read_varint bytes1 «at»
        let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (view, len) := val2
          let b ←
            core.cmp.PartialEq.ne.trait_default
              wire.Kind.Insts.CoreCmpPartialEqKind wire.Kind.Finalize
              wire.Kind.Nullify
          if b
          then
            let o3 ← wire.read_varint bytes1 len
            let cf3 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let (_, i) := val3
              let o4 ← lift (Usize.checked_add i payload)
              let cf4 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o4
              match cf4 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i1 := Slice.len bytes1
                core.bool.Bool.then_some (val4 <= i1)
                  ({
                     epoch,
                     slot := { view, kind := wire.Kind.Finalize },
                     len := val4
                   } : wire.Subject)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  wire.Subject residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                wire.Subject residual
          else
            let i := Slice.len bytes1
            core.bool.Bool.then_some (len <= i)
              ({ epoch, slot := { view, kind := wire.Kind.Finalize }, len } :
              wire.Subject)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            wire.Subject residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          wire.Subject residual
    | _ => ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      wire.Subject residual

/-- [chain_relay::wire::REFUSE]
    Source: 'relay/src/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.wire.REFUSE : Std.U8 := 131#u8

/-- [chain_relay::wire::FILL]
    Source: 'relay/src/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.wire.FILL : Std.U8 := 130#u8

/-- [chain_relay::wire::ASK]
    Source: 'relay/src/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.wire.ASK : Std.U8 := 129#u8

/-- [chain_relay::wire::ANNOUNCE]
    Source: 'relay/src/wire.rs' -/
@[global_simps, irreducible] def _root_.chain_relay.wire.ANNOUNCE : Std.U8 := 128#u8

/-- [chain_relay::wire::{chain_relay::wire::Message}::encode]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Message.encode (self : wire.Message) : Result bytes.bytes.Bytes := do
  let out ←
    match self with
    | wire.Message.Announce subject frame digest =>
      do
      let out1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) wire.ANNOUNCE
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref digest
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref subject
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
      let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref frame
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
    | wire.Message.Ask digest salt held =>
      do
      let out1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) wire.ASK
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref digest
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref salt
      let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
      let s2 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref held
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
    | wire.Message.Fill digest parts =>
      do
      let out1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) wire.FILL
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref digest
      let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
      let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref parts
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
    | wire.Message.Refuse digest =>
      do
      let out1 ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) wire.REFUSE
      let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref digest
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  bytes.bytes.Bytes.Insts.CoreConvertFromVecU8.from out

/-- [chain_relay::wire::{chain_relay::wire::Message}::decode]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Message.decode
  (bytes1 : bytes.bytes.Bytes) (digest : Std.Usize) (payload : Std.Usize) :
  Result (Option wire.Message)
  := do
  let i ← bytes.bytes.Bytes.len bytes1
  if i <= digest
  then ok none
  else
    let i1 ← 1#usize + digest
    let rest ←
      bytes.bytes.Bytes.slice
        (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.Usize)
        bytes1 { start := i1 }
    let i2 ← 1#usize + digest
    let digest1 ←
      bytes.bytes.Bytes.slice
        (core.ops.range.Range.Insts.CoreOpsRangeRangeBounds Std.Usize) bytes1
        { start := 1#usize, «end» := i2 }
    let s ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref bytes1
    let i3 ← Slice.index_usize s 0#usize
    match i3 with
    | 128#uscalar =>
      let s1 ← bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref rest
      let o ← wire.read_subject s1 payload
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b ←
          bytes.bytes.Bytes.slice
            (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.Usize)
            rest { «end» := val.len }
        let b1 ←
          bytes.bytes.Bytes.slice
            (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.Usize)
            rest { start := val.len }
        ok (some (wire.Message.Announce b b1 digest1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          wire.Message residual
    | 129#uscalar =>
      let _ ← Slice.index_usize s 0#usize
      let i4 ← bytes.bytes.Bytes.len rest
      if i4 >= wire.SALT
      then
        let b ←
          bytes.bytes.Bytes.slice
            (core.ops.range.RangeTo.Insts.CoreOpsRangeRangeBounds Std.Usize)
            rest { «end» := wire.SALT }
        let b1 ←
          bytes.bytes.Bytes.slice
            (core.ops.range.RangeFrom.Insts.CoreOpsRangeRangeBounds Std.Usize)
            rest { start := wire.SALT }
        ok (some (wire.Message.Ask digest1 b b1))
      else ok none
    | 130#uscalar => ok (some (wire.Message.Fill digest1 rest))
    | 131#uscalar =>
      let _ ← Slice.index_usize s 0#usize
      let b ← bytes.bytes.Bytes.is_empty rest
      if b
      then ok (some (wire.Message.Refuse digest1))
      else ok none
    | _ => ok none

/-- [chain_relay::wire::is_relay]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.is_relay (bytes1 : Slice Std.U8) : Result Bool := do
  let b ← core.slice.Slice.is_empty bytes1
  if b
  then ok false
  else
    let i ← Slice.index_usize bytes1 0#usize
    if wire.ANNOUNCE <= i
    then let i1 ← Slice.index_usize bytes1 0#usize
         ok (i1 <= wire.REFUSE)
    else ok false

/-- [chain_relay::wire::read_bits]: loop body 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop_body]
def _root_.chain_relay.wire.read_bits_loop0.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Slice.index_usize bytes1 i1
    let i3 ← i % 8#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u8)
    let bits1 ← alloc.vec.Vec.push bits (i5 = 1#u8)
    ok (cont (iter1, bits1))

/-- [chain_relay::wire::read_bits]: loop 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop]
def _root_.chain_relay.wire.read_bits_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (bits : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, bits1) => wire.read_bits_loop0.body bytes1 iter1 bits1)
    (iter, bits)

/-- [chain_relay::wire::read_bits]: loop body 1:
    Source: 'relay/src/wire.rs' -/
@[rust_loop_body]
def _root_.chain_relay.wire.read_bits_loop1.body
  (bytes1 : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec Bool))
    (alloc.vec.Vec Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let i1 ← i / 8#usize
    let i2 ← Slice.index_usize bytes1 i1
    let i3 ← i % 8#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u8)
    let bits1 ← alloc.vec.Vec.push bits (i5 = 1#u8)
    ok (cont (iter1, bits1))

/-- [chain_relay::wire::read_bits]: loop 1:
    Source: 'relay/src/wire.rs' -/
@[rust_loop]
def _root_.chain_relay.wire.read_bits_loop1
  (iter : core.ops.range.Range Std.Usize) (bytes1 : Slice Std.U8)
  (bits : alloc.vec.Vec Bool) :
  Result (alloc.vec.Vec Bool)
  := do
  loop
    (fun (iter1, bits1) => wire.read_bits_loop1.body bytes1 iter1 bits1)
    (iter, bits)

/-- [chain_relay::wire::read_bits]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.read_bits
  (bytes1 : Slice Std.U8) (len : Std.Usize) :
  Result (Option (alloc.vec.Vec Bool))
  := do
  let whole ← len / 8#usize
  let rest ← len % 8#usize
  let i := Slice.len bytes1
  let i1 ← core.num.Usize.div_ceil len 8#usize
  if i < i1
  then ok none
  else
    if rest > 0#usize
    then
      let i2 ← Slice.index_usize bytes1 whole
      let i3 ← i2 >>> rest
      if i3 != 0#u8
      then ok none
      else
        let bits := alloc.vec.Vec.with_capacity Bool len
        let bits1 ←
          wire.read_bits_loop0 { start := 0#usize, «end» := len } bytes1 bits
        ok (some bits1)
    else
      let bits := alloc.vec.Vec.with_capacity Bool len
      let bits1 ←
        wire.read_bits_loop1 { start := 0#usize, «end» := len } bytes1 bits
      ok (some bits1)

/-- [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Kind}::clone]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Kind.Insts.CoreCloneClone.clone
  (self : wire.Kind) : Result wire.Kind := do
  ok self

/-- Trait implementation: [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Kind}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Kind.Insts.CoreCloneClone : core.clone.Clone wire.Kind := {
  clone := wire.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::wire::{impl core::marker::Copy for chain_relay::wire::Kind}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Kind.Insts.CoreMarkerCopy : core.marker.Copy wire.Kind := {
  cloneInst := wire.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_relay::wire::{impl core::marker::StructuralPartialEq for chain_relay::wire::Kind}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq wire.Kind := {
}

/-- [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Kind}::assert_fields_are_eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : wire.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Kind}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Kind.Insts.CoreCmpEq : core.cmp.Eq wire.Kind := {
  partialEqInst := wire.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := wire.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Slot}::clone]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Slot.Insts.CoreCloneClone.clone
  (self : wire.Slot) : Result wire.Slot := do
  ok self

/-- Trait implementation: [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Slot}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Slot.Insts.CoreCloneClone : core.clone.Clone wire.Slot := {
  clone := wire.Slot.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::wire::{impl core::marker::Copy for chain_relay::wire::Slot}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Slot.Insts.CoreMarkerCopy : core.marker.Copy wire.Slot := {
  cloneInst := wire.Slot.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_relay::wire::{impl core::marker::StructuralPartialEq for chain_relay::wire::Slot}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Slot.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq wire.Slot := {
}

/-- [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Slot}::assert_fields_are_eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Slot.Insts.CoreCmpEq.assert_fields_are_eq
  (self : wire.Slot) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Slot}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Slot.Insts.CoreCmpEq : core.cmp.Eq wire.Slot := {
  partialEqInst := wire.Slot.Insts.CoreCmpPartialEqSlot
  assert_fields_are_eq := wire.Slot.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Subject}::clone]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Subject.Insts.CoreCloneClone.clone
  (self : wire.Subject) : Result wire.Subject := do
  ok self

/-- Trait implementation: [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Subject}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Subject.Insts.CoreCloneClone : core.clone.Clone wire.Subject := {
  clone := wire.Subject.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::wire::{impl core::marker::Copy for chain_relay::wire::Subject}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Subject.Insts.CoreMarkerCopy : core.marker.Copy wire.Subject := {
  cloneInst := wire.Subject.Insts.CoreCloneClone
}

/-- Trait implementation: [chain_relay::wire::{impl core::marker::StructuralPartialEq for chain_relay::wire::Subject}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Subject.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq wire.Subject := {
}

/-- [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Subject> for chain_relay::wire::Subject}::eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Subject.Insts.CoreCmpPartialEqSubject.eq
  (self : wire.Subject) (other : wire.Subject) : Result Bool := do
  if self.epoch = other.epoch
  then
    let b ← wire.Slot.Insts.CoreCmpPartialEqSlot.eq self.slot other.slot
    if b
    then ok (self.len = other.len)
    else ok false
  else ok false

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Subject> for chain_relay::wire::Subject}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
impl_def wire.Subject.Insts.CoreCmpPartialEqSubject : core.cmp.PartialEq
  wire.Subject wire.Subject := {
  eq := wire.Subject.Insts.CoreCmpPartialEqSubject.eq
  ne := core.cmp.PartialEq.ne.trait_default
    wire.Subject.Insts.CoreCmpPartialEqSubject
}

/-- [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Subject}::assert_fields_are_eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Subject.Insts.CoreCmpEq.assert_fields_are_eq
  (self : wire.Subject) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Subject}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Subject.Insts.CoreCmpEq : core.cmp.Eq wire.Subject := {
  partialEqInst := wire.Subject.Insts.CoreCmpPartialEqSubject
  assert_fields_are_eq := wire.Subject.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [chain_relay::wire::write_varint]: loop body 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop_body]
def _root_.chain_relay.wire.write_varint_loop.body
  (out : alloc.vec.Vec Std.U8) (value : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64) ((alloc.vec.Vec
    Std.U8) × Std.U64))
  := do
  if value >= 128#u64
  then
    let i ← lift (UScalar.cast .U8 value)
    let i1 ← lift (i ||| 128#u8)
    let out1 ← alloc.vec.Vec.push out i1
    let value1 ← value >>> 7#i32
    ok (cont (out1, value1))
  else ok (done (out, value))

/-- [chain_relay::wire::write_varint]: loop 0:
    Source: 'relay/src/wire.rs' -/
@[rust_loop]
def _root_.chain_relay.wire.write_varint_loop
  (out : alloc.vec.Vec Std.U8) (value : Std.U64) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64)
  := do
  loop
    (fun (out1, value1) => wire.write_varint_loop.body out1 value1)
    (out, value)

/-- [chain_relay::wire::write_varint]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.write_varint
  (out : alloc.vec.Vec Std.U8) (value : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (out1, value1) ← wire.write_varint_loop out value
  let i ← lift (UScalar.cast .U8 value1)
  alloc.vec.Vec.push out1 i

/-- [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Message}::clone]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Message.Insts.CoreCloneClone.clone
  (self : wire.Message) : Result wire.Message := do
  match self with
  | wire.Message.Announce __self_0 __self_1 __self_2 =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_0
    let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    let b2 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_2
    ok (wire.Message.Announce b b1 b2)
  | wire.Message.Ask __self_0 __self_1 __self_2 =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_0
    let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    let b2 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_2
    ok (wire.Message.Ask b b1 b2)
  | wire.Message.Fill __self_0 __self_1 =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_0
    let b1 ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_1
    ok (wire.Message.Fill b b1)
  | wire.Message.Refuse __self_0 =>
    let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone __self_0
    ok (wire.Message.Refuse b)

/-- Trait implementation: [chain_relay::wire::{impl core::clone::Clone for chain_relay::wire::Message}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Message.Insts.CoreCloneClone : core.clone.Clone wire.Message := {
  clone := wire.Message.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [chain_relay::wire::{impl core::marker::StructuralPartialEq for chain_relay::wire::Message}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Message.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq wire.Message := {
}

/-- [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Message> for chain_relay::wire::Message}::eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Message.Insts.CoreCmpPartialEqMessage.eq
  (self : wire.Message) (other : wire.Message) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | wire.Message.Announce __self_0 __self_1 __self_2 =>
      match other with
      | wire.Message.Announce __arg1_0 __arg1_1 __arg1_2 =>
        let b ←
          bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_0 __arg1_0
        if b
        then
          let b1 ←
            bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
          if b1
          then
            bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_2 __arg1_2
          else ok false
        else ok false
      | wire.Message.Ask _ _ _ => fail panic
      | wire.Message.Fill _ _ => fail panic
      | wire.Message.Refuse _ => fail panic
    | wire.Message.Ask __self_0 __self_1 __self_2 =>
      match other with
      | wire.Message.Announce _ _ _ => fail panic
      | wire.Message.Ask __arg1_0 __arg1_1 __arg1_2 =>
        let b ←
          bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_0 __arg1_0
        if b
        then
          let b1 ←
            bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
          if b1
          then
            bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_2 __arg1_2
          else ok false
        else ok false
      | wire.Message.Fill _ _ => fail panic
      | wire.Message.Refuse _ => fail panic
    | wire.Message.Fill __self_0 __self_1 =>
      match other with
      | wire.Message.Announce _ _ _ => fail panic
      | wire.Message.Ask _ _ _ => fail panic
      | wire.Message.Fill __arg1_0 __arg1_1 =>
        let b ←
          bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_0 __arg1_0
        if b
        then bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_1 __arg1_1
        else ok false
      | wire.Message.Refuse _ => fail panic
    | wire.Message.Refuse __self_0 =>
      match other with
      | wire.Message.Announce _ _ _ => fail panic
      | wire.Message.Ask _ _ _ => fail panic
      | wire.Message.Fill _ _ => fail panic
      | wire.Message.Refuse __arg1_0 =>
        bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq __self_0 __arg1_0
  else ok false

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::PartialEq<chain_relay::wire::Message> for chain_relay::wire::Message}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
impl_def wire.Message.Insts.CoreCmpPartialEqMessage : core.cmp.PartialEq
  wire.Message wire.Message := {
  eq := wire.Message.Insts.CoreCmpPartialEqMessage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    wire.Message.Insts.CoreCmpPartialEqMessage
}

/-- [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Message}::assert_fields_are_eq]:
    Source: 'relay/src/wire.rs' -/
def _root_.chain_relay.wire.Message.Insts.CoreCmpEq.assert_fields_are_eq
  (self : wire.Message) : Result Unit := do
  ok ()

/-- Trait implementation: [chain_relay::wire::{impl core::cmp::Eq for chain_relay::wire::Message}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.Message.Insts.CoreCmpEq : core.cmp.Eq wire.Message := {
  partialEqInst := wire.Message.Insts.CoreCmpPartialEqMessage
  assert_fields_are_eq := wire.Message.Insts.CoreCmpEq.assert_fields_are_eq
}

end chain_relay
