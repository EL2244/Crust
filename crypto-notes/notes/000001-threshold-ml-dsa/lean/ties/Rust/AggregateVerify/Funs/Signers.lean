-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.ApiMessage
import Rust.AggregateVerify.Funs.ApiNeed
import Rust.AggregateVerify.Funs.Header
import Rust.AggregateVerify.Funs.Messages
import Rust.AggregateVerify.Funs.PairList
import Rust.AggregateVerify.Funs.Picked
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.ApiNeed
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Signers
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::new]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.new
  {T0 : Type} (coreconvertAsRefT0MessageInst : core.convert.AsRef T0
  api.message.Message) (id : header.Id) (message : T0)
  (bits : alloc.vec.Vec Std.U64) (weight : Std.U64) (total : Std.U64) :
  Result signers.Signers
  := do
  let m ← coreconvertAsRefT0MessageInst.as_ref message
  let m1 ← api.message.Message.Insts.CoreCloneClone.clone m
  ok { id, signed := (signers.Signed.One m1), bits, weight, total }

/-- [aggregate_verify::signers::{impl core::clone::Clone for aggregate_verify::signers::Signed}::clone]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signed.Insts.CoreCloneClone.clone
  (self : signers.Signed) : Result signers.Signed := do
  match self with
  | signers.Signed.One __self_0 =>
    let m ← api.message.Message.Insts.CoreCloneClone.clone __self_0
    ok (signers.Signed.One m)
  | signers.Signed.Pairs __self_0 =>
    let pl ← pair_list.PairList.Insts.CoreCloneClone.clone __self_0
    ok (signers.Signed.Pairs pl)

/-- [aggregate_verify::signers::{impl core::clone::Clone for aggregate_verify::signers::Signers}::clone]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.Insts.CoreCloneClone.clone
  (self : signers.Signers) : Result signers.Signers := do
  let i ← header.Id.Insts.CoreCloneClone.clone self.id
  let s ← signers.Signed.Insts.CoreCloneClone.clone self.signed
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 self.bits
  let i1 ← lift (core.clone.impls.CloneU64.clone self.weight)
  let i2 ← lift (core.clone.impls.CloneU64.clone self.total)
  ok { id := i, signed := s, bits := v, weight := i1, total := i2 }

/-- Trait implementation: [aggregate_verify::signers::{impl core::clone::Clone for aggregate_verify::signers::Signers}]
    Source: 'aggregate/verify/src/signers.rs' -/
@[reducible]
def _root_.aggregate_verify.signers.Signers.Insts.CoreCloneClone : core.clone.Clone signers.Signers
  := {
  clone := signers.Signers.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_verify::signers::{impl core::clone::Clone for aggregate_verify::signers::Signed}]
    Source: 'aggregate/verify/src/signers.rs' -/
@[reducible]
def _root_.aggregate_verify.signers.Signed.Insts.CoreCloneClone : core.clone.Clone signers.Signed := {
  clone := signers.Signed.Insts.CoreCloneClone.clone
}

/-- [aggregate_verify::signers::same]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.same (x : signers.Signed) (y : signers.Signed) : Result Bool := do
  match x with
  | signers.Signed.One a =>
    match y with
    | signers.Signed.One b =>
      api.message.Message.Insts.CoreCmpPartialEqMessage.eq a b
    | signers.Signed.Pairs s =>
      let ml ← pair_list.PairList.messages s
      messages.MessageList.all_equal ml a
  | signers.Signed.Pairs a =>
    match y with
    | signers.Signed.One m =>
      let ml ← pair_list.PairList.messages a
      messages.MessageList.all_equal ml m
    | signers.Signed.Pairs b =>
      pair_list.PairList.Insts.CoreCmpPartialEqPairList.eq a b

/-- [aggregate_verify::signers::{impl core::cmp::PartialEq<aggregate_verify::signers::Signers> for aggregate_verify::signers::Signers}::eq]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.Insts.CoreCmpPartialEqSigners.eq
  (self : signers.Signers) (o : signers.Signers) : Result Bool := do
  let b ← header.Id.Insts.CoreCmpPartialEqId.eq self.id o.id
  if b
  then
    let b1 ←
      alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU64 self.bits
        o.bits
    if b1
    then signers.same self.signed o.signed
    else ok false
  else ok false

/-- Trait implementation: [aggregate_verify::signers::{impl core::cmp::PartialEq<aggregate_verify::signers::Signers> for aggregate_verify::signers::Signers}]
    Source: 'aggregate/verify/src/signers.rs' -/
@[reducible]
impl_def signers.Signers.Insts.CoreCmpPartialEqSigners : core.cmp.PartialEq
  signers.Signers signers.Signers := {
  eq := signers.Signers.Insts.CoreCmpPartialEqSigners.eq
  ne := core.cmp.PartialEq.ne.trait_default
    signers.Signers.Insts.CoreCmpPartialEqSigners
}

/-- Trait implementation: [aggregate_verify::signers::{impl core::cmp::Eq for aggregate_verify::signers::Signers}]
    Source: 'aggregate/verify/src/signers.rs' -/
@[reducible]
impl_def signers.Signers.Insts.CoreCmpEq : core.cmp.Eq signers.Signers := {
  partialEqInst := signers.Signers.Insts.CoreCmpPartialEqSigners
  assert_fields_are_eq := core.cmp.Eq.assert_fields_are_eq.trait_default
    signers.Signers.Insts.CoreCmpEq
}

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::index_list]: loop body 0:
    Source: 'aggregate/verify/src/signers.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.signers.Signers.index_list_loop.body
  (v : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (indices : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done indices)
  | some i =>
    let i1 ← i / 64#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v i1
    let i3 ← i % 64#usize
    let i4 ← i2 >>> i3
    let i5 ← lift (i4 &&& 1#u64)
    if i5 = 1#u64
    then
      let i6 ← lift (UScalar.cast .U32 i)
      let indices1 ← alloc.vec.Vec.push indices i6
      ok (cont (iter1, indices1))
    else ok (cont (iter1, indices))

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::index_list]: loop 0:
    Source: 'aggregate/verify/src/signers.rs' -/
@[rust_loop]
def _root_.aggregate_verify.signers.Signers.index_list_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (indices : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, indices1) => signers.Signers.index_list_loop.body v iter1
      indices1)
    (iter, indices)

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::index_list]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.index_list
  (self : signers.Signers) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len self.bits
  let i1 ← 64#usize * i
  signers.Signers.index_list_loop { start := 0#usize, «end» := i1 } self.bits
    (alloc.vec.Vec.new Std.U32)

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::indices]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.indices
  (self : signers.Signers) :
  Result (alloc.vec.into_iter.IntoIter Std.U32)
  := do
  let v ← signers.Signers.index_list self
  alloc.vec.IntoIteratorVec.into_iter v

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::pair]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.pair
  (self : signers.Signers) (i : Std.Usize) (index : Std.U32) :
  Result (Option (Std.U32 × api.message.Message))
  := do
  match self.signed with
  | signers.Signed.One m =>
    let m1 ← api.message.Message.Insts.CoreCloneClone.clone m
    ok (some (index, m1))
  | signers.Signed.Pairs s =>
    let ml ← pair_list.PairList.messages s
    let o ← messages.MessageList.message ml i
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val => ok (some (index, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (Std.U32 × api.message.Message) residual

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{impl core::ops::function::FnMut<((usize, u32),), core::option::Option<(u32, aggregate_verify::api::message::Message)>> for aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{closure}<'_0>}::call_mut]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeU32OptionPairU32Message.call_mut
  (c : signers.Signers.pairs.closure) (tupled_args : (Std.Usize × Std.U32)) :
  Result ((Option (Std.U32 × api.message.Message)) ×
    signers.Signers.pairs.closure)
  := do
  let (i, index) := tupled_args
  let o ← signers.Signers.pair c i index
  ok (o, c)

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{impl core::ops::function::FnOnce<((usize, u32),), core::option::Option<(u32, aggregate_verify::api::message::Message)>> for aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{closure}<'_0>}::call_once]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeU32OptionPairU32Message.call_once
  (c : signers.Signers.pairs.closure) (p : (Std.Usize × Std.U32)) :
  Result (Option (Std.U32 × api.message.Message))
  := do
  let (o, _) ←
    signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeU32OptionPairU32Message.call_mut
      c p
  ok o

/-- Trait implementation: [aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{impl core::ops::function::FnOnce<((usize, u32),), core::option::Option<(u32, aggregate_verify::api::message::Message)>> for aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{closure}<'_0>}]
    Source: 'aggregate/verify/src/signers.rs' -/
@[reducible]
def _root_.aggregate_verify.signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeU32OptionPairU32Message
  : core.ops.function.FnOnce signers.Signers.pairs.closure (Std.Usize ×
  Std.U32) (Option (Std.U32 × api.message.Message)) := {
  call_once :=
    signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeU32OptionPairU32Message.call_once
}

/-- Trait implementation: [aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{impl core::ops::function::FnMut<((usize, u32),), core::option::Option<(u32, aggregate_verify::api::message::Message)>> for aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{closure}<'_0>}]
    Source: 'aggregate/verify/src/signers.rs' -/
@[reducible]
def _root_.aggregate_verify.signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeU32OptionPairU32Message
  : core.ops.function.FnMut signers.Signers.pairs.closure (Std.Usize × Std.U32)
  (Option (Std.U32 × api.message.Message)) := {
  FnOnceInst :=
    signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeU32OptionPairU32Message
  call_mut :=
    signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeU32OptionPairU32Message.call_mut
}

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.pairs
  (self : signers.Signers) :
  Result (core.iter.adapters.filter_map.FilterMap
    (core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter
    Std.U32)) signers.Signers.pairs.closure)
  := do
  let ii ← signers.Signers.indices self
  let e ←
    core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorVecIntoIter Std.U32) ii
  core.iter.traits.iterator.Iterator.filter_map.default
    (core.iter.traits.iterator.IteratorEnumerate
    (core.iter.traits.iterator.IteratorVecIntoIter Std.U32))
    signers.Signers.pairs.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeU32OptionPairU32Message
    e self

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::weight]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.impl.weight (self : signers.Signers) : Result Std.U64 := do
  ok self.weight

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::meets]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.meets
  (self : signers.Signers) (n : api.need.Need) : Result Bool := do
  api.need.Need.met n self.weight self.total

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::id]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.impl.id (self : signers.Signers) : Result header.Id := do
  ok self.id

end aggregate_verify
