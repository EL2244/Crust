-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Padding
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiMessage
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::api::message::MAX_M_PRIME]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.api.message.MAX_M_PRIME : Std.Usize := 207#usize

/-- [aggregate_verify::api::message::{impl core::clone::Clone for aggregate_verify::api::message::Message}::clone]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.Insts.CoreCloneClone.clone
  (self : api.message.Message) : Result api.message.Message := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.len)
  let a ← core.array.CloneArray.clone core.clone.CloneU64 self.words
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.mprime
  ok { len := i, words := a, mprime := a1 }

/-- Trait implementation: [aggregate_verify::api::message::{impl core::clone::Clone for aggregate_verify::api::message::Message}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.Message.Insts.CoreCloneClone : core.clone.Clone
  api.message.Message := {
  clone := api.message.Message.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_verify::api::message::{impl core::marker::StructuralPartialEq for aggregate_verify::api::message::Message}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.Message.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq api.message.Message := {
}

/-- [aggregate_verify::api::message::{impl core::cmp::PartialEq<aggregate_verify::api::message::Message> for aggregate_verify::api::message::Message}::eq]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.Insts.CoreCmpPartialEqMessage.eq
  (self : api.message.Message) (other : api.message.Message) :
  Result Bool
  := do
  if self.len = other.len
  then
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 self.words
        other.words
    if b
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.mprime
        other.mprime
    else ok false
  else ok false

/-- Trait implementation: [aggregate_verify::api::message::{impl core::cmp::PartialEq<aggregate_verify::api::message::Message> for aggregate_verify::api::message::Message}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
impl_def api.message.Message.Insts.CoreCmpPartialEqMessage : core.cmp.PartialEq
  api.message.Message api.message.Message := {
  eq := api.message.Message.Insts.CoreCmpPartialEqMessage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    api.message.Message.Insts.CoreCmpPartialEqMessage
}

/-- [aggregate_verify::api::message::{impl core::cmp::Eq for aggregate_verify::api::message::Message}::assert_fields_are_eq]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.Insts.CoreCmpEq.assert_fields_are_eq
  (self : api.message.Message) : Result Unit := do
  ok ()

/-- Trait implementation: [aggregate_verify::api::message::{impl core::cmp::Eq for aggregate_verify::api::message::Message}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.Message.Insts.CoreCmpEq : core.cmp.Eq api.message.Message := {
  partialEqInst := api.message.Message.Insts.CoreCmpPartialEqMessage
  assert_fields_are_eq :=
    api.message.Message.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [aggregate_verify::api::message::{impl core::clone::Clone for aggregate_verify::api::message::PreHash}::clone]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.PreHash.Insts.CoreCloneClone.clone
  (self : api.message.PreHash) : Result api.message.PreHash := do
  ok self

/-- Trait implementation: [aggregate_verify::api::message::{impl core::clone::Clone for aggregate_verify::api::message::PreHash}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.PreHash.Insts.CoreCloneClone : core.clone.Clone
  api.message.PreHash := {
  clone := api.message.PreHash.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_verify::api::message::{impl core::marker::Copy for aggregate_verify::api::message::PreHash}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.PreHash.Insts.CoreMarkerCopy : core.marker.Copy
  api.message.PreHash := {
  cloneInst := api.message.PreHash.Insts.CoreCloneClone
}

/-- Trait implementation: [aggregate_verify::api::message::{impl core::marker::StructuralPartialEq for aggregate_verify::api::message::PreHash}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.PreHash.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq api.message.PreHash := {
}

/-- [aggregate_verify::api::message::{impl core::cmp::PartialEq<aggregate_verify::api::message::PreHash> for aggregate_verify::api::message::PreHash}::eq]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.PreHash.Insts.CoreCmpPartialEqPreHash.eq
  (self : api.message.PreHash) (other : api.message.PreHash) :
  Result Bool
  := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [aggregate_verify::api::message::{impl core::cmp::PartialEq<aggregate_verify::api::message::PreHash> for aggregate_verify::api::message::PreHash}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
impl_def api.message.PreHash.Insts.CoreCmpPartialEqPreHash : core.cmp.PartialEq
  api.message.PreHash api.message.PreHash := {
  eq := api.message.PreHash.Insts.CoreCmpPartialEqPreHash.eq
  ne := core.cmp.PartialEq.ne.trait_default
    api.message.PreHash.Insts.CoreCmpPartialEqPreHash
}

/-- [aggregate_verify::api::message::{impl core::cmp::Eq for aggregate_verify::api::message::PreHash}::assert_fields_are_eq]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.PreHash.Insts.CoreCmpEq.assert_fields_are_eq
  (self : api.message.PreHash) : Result Unit := do
  ok ()

/-- Trait implementation: [aggregate_verify::api::message::{impl core::cmp::Eq for aggregate_verify::api::message::PreHash}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.PreHash.Insts.CoreCmpEq : core.cmp.Eq api.message.PreHash := {
  partialEqInst := api.message.PreHash.Insts.CoreCmpPartialEqPreHash
  assert_fields_are_eq :=
    api.message.PreHash.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [aggregate_verify::api::message::{impl core::clone::Clone for aggregate_verify::api::message::TooLong}::clone]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.TooLong.Insts.CoreCloneClone.clone
  (self : api.message.TooLong) : Result api.message.TooLong := do
  ok self

/-- Trait implementation: [aggregate_verify::api::message::{impl core::clone::Clone for aggregate_verify::api::message::TooLong}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.TooLong.Insts.CoreCloneClone : core.clone.Clone
  api.message.TooLong := {
  clone := api.message.TooLong.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [aggregate_verify::api::message::{impl core::marker::Copy for aggregate_verify::api::message::TooLong}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.TooLong.Insts.CoreMarkerCopy : core.marker.Copy
  api.message.TooLong := {
  cloneInst := api.message.TooLong.Insts.CoreCloneClone
}

/-- Trait implementation: [aggregate_verify::api::message::{impl core::marker::StructuralPartialEq for aggregate_verify::api::message::TooLong}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.TooLong.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq api.message.TooLong := {
}

/-- [aggregate_verify::api::message::{impl core::cmp::PartialEq<aggregate_verify::api::message::TooLong> for aggregate_verify::api::message::TooLong}::eq]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.TooLong.Insts.CoreCmpPartialEqTooLong.eq
  (self : api.message.TooLong) (other : api.message.TooLong) :
  Result Bool
  := do
  ok true

/-- Trait implementation: [aggregate_verify::api::message::{impl core::cmp::PartialEq<aggregate_verify::api::message::TooLong> for aggregate_verify::api::message::TooLong}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
impl_def api.message.TooLong.Insts.CoreCmpPartialEqTooLong : core.cmp.PartialEq
  api.message.TooLong api.message.TooLong := {
  eq := api.message.TooLong.Insts.CoreCmpPartialEqTooLong.eq
  ne := core.cmp.PartialEq.ne.trait_default
    api.message.TooLong.Insts.CoreCmpPartialEqTooLong
}

/-- [aggregate_verify::api::message::{impl core::cmp::Eq for aggregate_verify::api::message::TooLong}::assert_fields_are_eq]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.TooLong.Insts.CoreCmpEq.assert_fields_are_eq
  (self : api.message.TooLong) : Result Unit := do
  ok ()

/-- Trait implementation: [aggregate_verify::api::message::{impl core::cmp::Eq for aggregate_verify::api::message::TooLong}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.TooLong.Insts.CoreCmpEq : core.cmp.Eq api.message.TooLong := {
  partialEqInst := api.message.TooLong.Insts.CoreCmpPartialEqTooLong
  assert_fields_are_eq :=
    api.message.TooLong.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [aggregate_verify::api::message::{impl core::convert::AsRef<aggregate_verify::api::message::Message> for aggregate_verify::api::message::Message}::as_ref]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.Insts.CoreConvertAsRefMessage.as_ref
  (self : api.message.Message) : Result api.message.Message := do
  ok self

/-- Trait implementation: [aggregate_verify::api::message::{impl core::convert::AsRef<aggregate_verify::api::message::Message> for aggregate_verify::api::message::Message}]
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.Message.Insts.CoreConvertAsRefMessage : core.convert.AsRef
  api.message.Message api.message.Message := {
  as_ref := api.message.Message.Insts.CoreConvertAsRefMessage.as_ref
}

/-- [aggregate_verify::api::message::read_words]: loop body 0:
    Source: 'aggregate/verify/src/api/message.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.api.message.read_words_loop.body
  (mprime : Array Std.U8 208#usize) (iter : core.ops.range.Range Std.Usize)
  (words : Array Std.U64 27#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    27#usize)) (Array Std.U64 27#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words)
  | some i =>
    let eight := Array.repeat 8#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut eight)
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) mprime
        { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let eight1 := to_slice_mut_back s2
    let i4 ← lift (core.num.U64.from_le_bytes eight1)
    let a ← Array.update words i i4
    ok (cont (iter1, a))

/-- [aggregate_verify::api::message::read_words]: loop 0:
    Source: 'aggregate/verify/src/api/message.rs' -/
@[rust_loop]
def _root_.aggregate_verify.api.message.read_words_loop
  (iter : core.ops.range.Range Std.Usize) (words : Array Std.U64 27#usize)
  (mprime : Array Std.U8 208#usize) :
  Result (Array Std.U64 27#usize)
  := do
  loop
    (fun (iter1, words1) => api.message.read_words_loop.body mprime iter1
      words1)
    (iter, words)

/-- [aggregate_verify::api::message::read_words]:
    Source: 'aggregate/verify/src/api/message.rs' -/
@[reducible]
def _root_.aggregate_verify.api.message.read_words
  (words : Array Std.U64 27#usize) (mprime : Array Std.U8 208#usize)
  (n : Std.Usize) :
  Result (Array Std.U64 27#usize)
  := do
  api.message.read_words_loop { start := 0#usize, «end» := n } words mprime

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::again]: loop body 0:
    Source: 'aggregate/verify/src/api/message.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.api.message.Message.again_loop.body
  (body : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (mprime : Array Std.U8 208#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    208#usize)) (Array Std.U8 208#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mprime)
  | some i =>
    let i1 ← 8#usize * i
    let i2 ← 8#usize * i
    let i3 ← i2 + 8#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) mprime
        { start := i1, «end» := i3 }
    let i4 ← Slice.index_usize body i
    let a ← lift (core.num.U64.to_le_bytes i4)
    let s1 ← lift (Array.to_slice a)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let mprime1 := index_mut_back s2
    ok (cont (iter1, mprime1))

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::again]: loop 0:
    Source: 'aggregate/verify/src/api/message.rs' -/
@[rust_loop]
def _root_.aggregate_verify.api.message.Message.again_loop
  (iter : core.ops.range.Range Std.Usize) (body : Slice Std.U64)
  (mprime : Array Std.U8 208#usize) :
  Result (Array Std.U8 208#usize)
  := do
  loop
    (fun (iter1, mprime1) => api.message.Message.again_loop.body body iter1
      mprime1)
    (iter, mprime)

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::again]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.again
  (len : Std.Usize) (body : Slice Std.U64) : Result api.message.Message := do
  let mprime := Array.repeat 208#usize 0#u8
  let i := Slice.len body
  let s ← lift (Array.to_slice mprime)
  let i1 := Slice.len s
  let i2 ← i1 / 8#usize
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
  let mprime1 ←
    api.message.Message.again_loop { start := 0#usize, «end» := i3 } body
      mprime
  let a ← padding.padded len body
  ok { len, words := a, mprime := mprime1 }

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::mprime]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.impl.mprime
  (self : api.message.Message) : Result (Slice Std.U8) := do
  core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.mprime
    { «end» := self.len }

/-- [aggregate_verify::api::message::{aggregate_verify::api::message::Message}::words]:
    Source: 'aggregate/verify/src/api/message.rs' -/
def _root_.aggregate_verify.api.message.Message.impl.words
  (self : api.message.Message) : Result (Array Std.U64 27#usize) := do
  ok self.words

end aggregate_verify
