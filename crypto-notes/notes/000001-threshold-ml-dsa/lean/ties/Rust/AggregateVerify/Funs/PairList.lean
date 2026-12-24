-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.Messages
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Models.Plain
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.Messages
import Rust.AggregateVerify.Types.PairList
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::pair_list::reached]: loop body 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.pair_list.reached_loop.body
  (all : Slice Std.U32) (index : Std.U32) («at» : Std.Usize) :
  Result (ControlFlow Std.Usize (Option Std.Usize))
  := do
  let i := Slice.len all
  if «at» < i
  then
    let i1 ← Slice.index_usize all «at»
    if i1 >= index
    then ok (done (some «at»))
    else let at1 ← «at» + 1#usize
         ok (cont at1)
  else ok (done none)

/-- [aggregate_verify::pair_list::reached]: loop 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.pair_list.reached_loop
  (all : Slice Std.U32) («at» : Std.Usize) (index : Std.U32) :
  Result (Option Std.Usize)
  := do
  loop
    (fun at1 => pair_list.reached_loop.body all index at1)
    «at»

/-- [aggregate_verify::pair_list::reached]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[reducible]
def _root_.aggregate_verify.pair_list.reached
  (all : Slice Std.U32) («at» : Std.Usize) (index : Std.U32) :
  Result (Option Std.Usize)
  := do
  pair_list.reached_loop all «at» index

/-- [aggregate_verify::pair_list::count_below]: loop body 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.pair_list.count_below_loop.body
  (all : Slice Std.U32) (index : Std.U32) (low : Std.Usize) (high : Std.Usize)
  :
  Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize)
  := do
  if low < high
  then
    let i ← high - low
    let i1 ← i / 2#usize
    let mid ← low + i1
    let i2 ← Slice.index_usize all mid
    if i2 < index
    then let low1 ← mid + 1#usize
         ok (cont (low1, high))
    else ok (cont (low, mid))
  else ok (done low)

/-- [aggregate_verify::pair_list::count_below]: loop 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.pair_list.count_below_loop
  (all : Slice Std.U32) (index : Std.U32) (low : Std.Usize) (high : Std.Usize)
  :
  Result Std.Usize
  := do
  loop
    (fun (low1, high1) => pair_list.count_below_loop.body all index low1 high1)
    (low, high)

/-- [aggregate_verify::pair_list::count_below]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.count_below
  (all : Slice Std.U32) (index : Std.U32) : Result Std.Usize := do
  let high := Slice.len all
  pair_list.count_below_loop all index 0#usize high

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::indices]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.PairList.indices
  (self : pair_list.PairList) : Result (Slice Std.U32) := do
  let i ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
  ok (alloc.vec.Vec.deref i.indices)

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::places]: loop body 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.pair_list.PairList.places_loop.body
  (wanted : Slice Std.U32) (all : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.Usize)) (Option (alloc.vec.Vec Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (some out))
  | some i =>
    let i1 ← Slice.index_usize wanted i
    let o1 ← pair_list.reached all «at» i1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 ← Slice.index_usize all val
      let i3 ← Slice.index_usize wanted i
      if i2 != i3
      then ok (done none)
      else let out1 ← alloc.vec.Vec.push out val
           ok (cont (iter1, val, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let o2 ←
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.Usize) residual
      ok (done o2)

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::places]: loop 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.pair_list.PairList.places_loop
  (iter : core.ops.range.Range Std.Usize) (wanted : Slice Std.U32)
  (all : Slice Std.U32) («at» : Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  loop
    (fun (iter1, at1, out1) => pair_list.PairList.places_loop.body wanted all
      iter1 at1 out1)
    (iter, «at», out)

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::places]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.PairList.places
  (self : pair_list.PairList) (wanted : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let all ← pair_list.PairList.indices self
  let b ← core.slice.Slice.is_empty wanted
  let «at» ←
    if b
    then ok 0#usize
    else
      do
      let i ← Slice.index_usize wanted 0#usize
      pair_list.count_below all i
  let i := Slice.len wanted
  let out := alloc.vec.Vec.with_capacity Std.Usize i
  let i1 := Slice.len wanted
  pair_list.PairList.places_loop { start := 0#usize, «end» := i1 } wanted all
    «at» out

/-- [aggregate_verify::pair_list::{impl core::cmp::PartialEq<aggregate_verify::pair_list::Inner> for aggregate_verify::pair_list::Inner}::eq]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.Inner.Insts.CoreCmpPartialEqInner.eq
  (self : pair_list.Inner) (other : pair_list.Inner) : Result Bool := do
  let b ←
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32 self.indices
      other.indices
  if b
  then
    messages.MessageList.Insts.CoreCmpPartialEqMessageList.eq self.messages
      other.messages
  else ok false

/-- Trait implementation: [aggregate_verify::pair_list::{impl core::cmp::PartialEq<aggregate_verify::pair_list::Inner> for aggregate_verify::pair_list::Inner}]
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[reducible]
impl_def pair_list.Inner.Insts.CoreCmpPartialEqInner : core.cmp.PartialEq
  pair_list.Inner pair_list.Inner := {
  eq := pair_list.Inner.Insts.CoreCmpPartialEqInner.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pair_list.Inner.Insts.CoreCmpPartialEqInner
}

/-- [aggregate_verify::pair_list::{impl core::cmp::PartialEq<aggregate_verify::pair_list::PairList> for aggregate_verify::pair_list::PairList}::eq]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.PairList.Insts.CoreCmpPartialEqPairList.eq
  (self : pair_list.PairList) (other : pair_list.PairList) : Result Bool := do
  alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq Global
    pair_list.Inner.Insts.CoreCmpPartialEqInner self other

/-- Trait implementation: [aggregate_verify::pair_list::{impl core::cmp::PartialEq<aggregate_verify::pair_list::PairList> for aggregate_verify::pair_list::PairList}]
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[reducible]
impl_def pair_list.PairList.Insts.CoreCmpPartialEqPairList : core.cmp.PartialEq
  pair_list.PairList pair_list.PairList := {
  eq := pair_list.PairList.Insts.CoreCmpPartialEqPairList.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pair_list.PairList.Insts.CoreCmpPartialEqPairList
}

/-- [aggregate_verify::pair_list::TAKEN]
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.pair_list.TAKEN : Result Std.Usize := do
  let i ← header.RING_KEYS
  let i1 ← lift (UScalar.cast .Usize i)
  i1 + 1#usize

/-- [aggregate_verify::pair_list::ROOM]
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.pair_list.ROOM : Std.Usize := 256#usize

/-- [aggregate_verify::pair_list::rising]: loop body 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.pair_list.rising_loop.body
  (indices : Slice Std.U32) (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done true)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Slice.index_usize indices i1
    let i3 ← Slice.index_usize indices i
    if i2 >= i3
    then ok (done false)
    else ok (cont iter1)

/-- [aggregate_verify::pair_list::rising]: loop 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.pair_list.rising_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.U32) :
  Result Bool
  := do
  loop
    (fun iter1 => pair_list.rising_loop.body indices iter1)
    iter

/-- [aggregate_verify::pair_list::rising]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.rising (indices : Slice Std.U32) : Result Bool := do
  let i := Slice.len indices
  pair_list.rising_loop { start := 1#usize, «end» := i } indices

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::filled]: loop body 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.pair_list.PairList.filled_loop.body
  {T0 : Type} {T1 : Type} (coreconvertAsRefT0MessageInst : core.convert.AsRef
  T0 api.message.Message) (coreitertraitsiteratorIteratorT1PairU32T0Inst :
  core.iter.traits.iterator.Iterator T1 (Std.U32 × T0)) (room : Std.Usize)
  (pairs : T1) (indices : alloc.vec.Vec Std.U32)
  (messages1 : messages.MessageList) :
  Result (ControlFlow (T1 × (alloc.vec.Vec Std.U32) × messages.MessageList)
    ((alloc.vec.Vec Std.U32) × messages.MessageList))
  := do
  let i := alloc.vec.Vec.len indices
  let i1 ← pair_list.TAKEN
  if i < i1
  then
    let (o, pairs1) ← coreitertraitsiteratorIteratorT1PairU32T0Inst.next pairs
    match o with
    | none => ok (done (indices, messages1))
    | some p =>
      let (index, m) := p
      let indices1 ← alloc.vec.Vec.push indices index
      let m1 ← coreconvertAsRefT0MessageInst.as_ref m
      let messages2 ← messages.MessageList.add messages1 m1 room
      ok (cont (pairs1, indices1, messages2))
  else ok (done (indices, messages1))

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::filled]: loop 0:
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[rust_loop]
def _root_.aggregate_verify.pair_list.PairList.filled_loop
  {T0 : Type} {T1 : Type} (coreconvertAsRefT0MessageInst : core.convert.AsRef
  T0 api.message.Message) (coreitertraitsiteratorIteratorT1PairU32T0Inst :
  core.iter.traits.iterator.Iterator T1 (Std.U32 × T0)) (pairs : T1)
  (room : Std.Usize) (indices : alloc.vec.Vec Std.U32)
  (messages1 : messages.MessageList) :
  Result ((alloc.vec.Vec Std.U32) × messages.MessageList)
  := do
  loop
    (fun (pairs1, indices1, messages2) => pair_list.PairList.filled_loop.body
      coreconvertAsRefT0MessageInst
      coreitertraitsiteratorIteratorT1PairU32T0Inst room pairs1 indices1
      messages2)
    (pairs, indices, messages1)

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::filled]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.PairList.filled
  {T0 : Type} {T1 : Type} (coreconvertAsRefT0MessageInst : core.convert.AsRef
  T0 api.message.Message) (coreitertraitsiteratorIteratorT1PairU32T0Inst :
  core.iter.traits.iterator.Iterator T1 (Std.U32 × T0)) (pairs : T1)
  (room : Std.Usize) :
  Result (core.result.Result pair_list.PairList pair_list.BadPairList)
  := do
  let indices := alloc.vec.Vec.with_capacity Std.U32 room
  let messages1 ← messages.MessageList.open room
  let (indices1, messages2) ←
    pair_list.PairList.filled_loop coreconvertAsRefT0MessageInst
      coreitertraitsiteratorIteratorT1PairU32T0Inst pairs room indices
      messages1
  let s := alloc.vec.Vec.deref indices1
  let b ← pair_list.rising s
  let r ← base.demand b ()
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b1 ← alloc.vec.Vec.is_empty Global indices1
    if b1
    then ok (core.result.Result.Err ())
    else
      let i := alloc.vec.Vec.len indices1
      let i1 ← i - 1#usize
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          indices1 i1
      let i3 ← lift (core.convert.num.FromU64U32.from i2)
      let i4 ← header.RING_KEYS
      if i3 >= i4
      then ok (core.result.Result.Err ())
      else
        let ml ← messages.MessageList.ended messages2
        let a ←
          alloc.sync.Arc.new ({ indices := indices1, messages := ml } :
            pair_list.Inner)
        ok (core.result.Result.Ok a)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pair_list.PairList (core.convert.FromSame pair_list.BadPairList) residual

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::new]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.PairList.new
  {T0 : Type} {T1 : Type} (coreconvertAsRefT0MessageInst : core.convert.AsRef
  T0 api.message.Message) (coreitertraitsiteratorIteratorT1PairU32T0Inst :
  core.iter.traits.iterator.Iterator T1 (Std.U32 × T0)) (pairs : T1) :
  Result (core.result.Result pair_list.PairList pair_list.BadPairList)
  := do
  pair_list.PairList.filled coreconvertAsRefT0MessageInst
    coreitertraitsiteratorIteratorT1PairU32T0Inst pairs pair_list.ROOM

end aggregate_verify
