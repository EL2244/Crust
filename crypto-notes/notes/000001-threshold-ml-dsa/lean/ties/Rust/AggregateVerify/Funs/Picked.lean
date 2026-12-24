-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.AllocSrcAlloc
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.FormsTwoLayer
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Messages
import Rust.AggregateVerify.Types.PairList
import Rust.AggregateVerify.Types.Signers
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::pair_list::{aggregate_verify::pair_list::PairList}::messages]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.PairList.messages
  (self : pair_list.PairList) : Result messages.MessageList := do
  let i ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
  ok i.messages

/-- [aggregate_verify::forms::two_layer::{impl core::borrow::Borrow<aggregate_verify::messages::MessageList> for aggregate_verify::forms::two_layer::Picked}::borrow]:
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.Picked.Insts.CoreBorrowBorrowMessageList.borrow
  (self : forms.two_layer.Picked) : Result messages.MessageList := do
  match self with
  | forms.two_layer.Picked.Whole pair_list1 =>
    pair_list.PairList.messages pair_list1
  | forms.two_layer.Picked.Own list => ok list

/-- Trait implementation: [aggregate_verify::forms::two_layer::{impl core::borrow::Borrow<aggregate_verify::messages::MessageList> for aggregate_verify::forms::two_layer::Picked}]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.Picked.Insts.CoreBorrowBorrowMessageList :
  core.borrow.Borrow forms.two_layer.Picked messages.MessageList := {
  borrow := forms.two_layer.Picked.Insts.CoreBorrowBorrowMessageList.borrow
}

/-- [aggregate_verify::pair_list::{impl core::clone::Clone for aggregate_verify::pair_list::PairList}::clone]:
    Source: 'aggregate/verify/src/pair_list.rs' -/
def _root_.aggregate_verify.pair_list.PairList.Insts.CoreCloneClone.clone
  (self : pair_list.PairList) : Result pair_list.PairList := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self
  ok a

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::of_pair_list]:
    Source: 'aggregate/verify/src/signers.rs' -/
def _root_.aggregate_verify.signers.Signers.of_pair_list
  (id : header.Id) (pair_list1 : pair_list.PairList)
  (bits : alloc.vec.Vec Std.U64) (weight : Std.U64) (total : Std.U64) :
  Result signers.Signers
  := do
  let pl ← pair_list.PairList.Insts.CoreCloneClone.clone pair_list1
  ok { id, signed := (signers.Signed.Pairs pl), bits, weight, total }

end aggregate_verify
