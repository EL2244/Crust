-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
import Rust.Chain.Funs.Bytes
import Rust.Chain.Funs.Committee
import Rust.Chain.Funs.Header
import Rust.Chain.Funs.List
import Rust.Chain.Funs.Vote
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::client::{impl core::clone::Clone for chain_core::client::Client}::clone]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.Insts.CoreCloneClone.clone
  (self : client.Client) : Result client.Client := do
  let i ← lift (core.clone.impls.CloneU64.clone self.length)
  let i1 ← lift (core.clone.impls.CloneU64.clone self.height)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.domain
  let c ← committee.Committee.Insts.CoreCloneClone.clone self.committee
  ok { length := i, height := i1, domain := a, committee := c }

/-- Trait implementation: [chain_core::client::{impl core::clone::Clone for chain_core::client::Client}]
    Source: 'core/src/client.rs' -/
@[reducible]
def _root_.chain_core.client.Client.Insts.CoreCloneClone : core.clone.Clone client.Client := {
  clone := client.Client.Insts.CoreCloneClone.clone
}

/-- [chain_core::client::named]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.named
  (turn : header.Header) (input : Slice Std.U8) :
  Result (Option committee.Committee)
  := do
  let o ← committee.Committee.decode input
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← header.Header.is_turn turn
    if b
    then
      let a ← committee.Committee.digest val
      let s ← lift (Array.to_slice a)
      let s1 ← lift (Array.to_slice turn.next)
      let b1 ← bytes.same s s1
      if b1
      then ok (some val)
      else ok none
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      committee.Committee residual

/-- [chain_core::client::{chain_core::client::Client}::start]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.start
  (length : Std.U64) (turn : header.Header) (committee1 : Slice Std.U8) :
  Result (Option client.Client)
  := do
  if length < 2#u64
  then ok none
  else
    let o ← client.named turn committee1
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← header.Header.digest turn
      ok (some
        { length, height := turn.height, domain := a, committee := val })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        client.Client residual

/-- [chain_core::client::{chain_core::client::Client}::height]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.impl.height (self : client.Client) : Result Std.U64 := do
  ok self.height

/-- [chain_core::client::{chain_core::client::Client}::domain]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.impl.domain
  (self : client.Client) : Result (Array Std.U8 48#usize) := do
  ok self.domain

/-- [chain_core::client::{chain_core::client::Client}::committee]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.impl.committee
  (self : client.Client) : Result committee.Committee := do
  ok self.committee

/-- [chain_core::client::{chain_core::client::Client}::finalized]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.finalized
  (self : client.Client) (header1 : header.Header) (view : Std.U64)
  (parent : Std.U64) (list1 : Slice Std.U8) :
  Result Bool
  := do
  let i ← header.epoch self.length header1.height
  let a ← header.Header.digest header1
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice header1.domain)
  let s2 ← lift (Array.to_slice self.domain)
  let b ← bytes.same s1 s2
  if b
  then
    let v1 ←
      vote.body (vote.Subject.Finalize
        { epoch := i, view, parent, payload := v })
    let s3 := alloc.vec.Vec.deref v1
    let i1 ← committee.Committee.size self.committee
    let i2 ← committee.quorum i1
    list.check self.committee self.domain s3 i2 list1
  else ok false

/-- [chain_core::client::{chain_core::client::Client}::attested]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.attested
  (self : client.Client) (header1 : header.Header) (count : Std.Usize)
  (list1 : Slice Std.U8) :
  Result Bool
  := do
  let n ← committee.Committee.size self.committee
  let i ← committee.faults n
  if count > i
  then
    let i1 ← committee.quorum n
    if count <= i1
    then
      let s ← lift (Array.to_slice header1.domain)
      let s1 ← lift (Array.to_slice self.domain)
      let b ← bytes.same s s1
      if b
      then
        let a ← header.Header.digest header1
        let s2 ← lift (Array.to_slice a)
        let v ← vote.attestation header1.height s2
        let s3 := alloc.vec.Vec.deref v
        list.check self.committee self.domain s3 count list1
      else ok false
    else ok false
  else ok false

/-- [chain_core::client::{chain_core::client::Client}::climb]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.climb
  (self : client.Client) (header1 : header.Header) :
  Result (Bool × client.Client)
  := do
  if header1.height <= self.height
  then ok (false, self)
  else
    let b ← header.Header.is_turn header1
    if b
    then ok (false, self)
    else ok (true, { self with height := header1.height })

/-- [chain_core::client::{chain_core::client::Client}::step]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.step
  (self : client.Client) (header1 : header.Header) (view : Std.U64)
  (parent : Std.U64) (list1 : Slice Std.U8) :
  Result (Bool × client.Client)
  := do
  let b ← client.Client.finalized self header1 view parent list1
  if b
  then client.Client.climb self header1
  else ok (false, self)

/-- [chain_core::client::{chain_core::client::Client}::step_attested]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.step_attested
  (self : client.Client) (header1 : header.Header) (count : Std.Usize)
  (list1 : Slice Std.U8) :
  Result (Bool × client.Client)
  := do
  let b ← client.Client.attested self header1 count list1
  if b
  then client.Client.climb self header1
  else ok (false, self)

/-- [chain_core::client::{chain_core::client::Client}::turn]:
    Source: 'core/src/client.rs' -/
def _root_.chain_core.client.Client.turn
  (self : client.Client) (header1 : header.Header) (list1 : Slice Std.U8)
  (committee1 : Slice Std.U8) :
  Result (Bool × client.Client)
  := do
  let i ← committee.Committee.size self.committee
  let i1 ← committee.quorum i
  let b ← client.Client.attested self header1 i1 list1
  if b
  then
    let o ← client.named header1 committee1
    match o with
    | none => ok (false, self)
    | some next =>
      let a ← header.Header.digest header1
      ok (true,
        { self with height := header1.height, domain := a, committee := next })
  else ok (false, self)

end chain_core
