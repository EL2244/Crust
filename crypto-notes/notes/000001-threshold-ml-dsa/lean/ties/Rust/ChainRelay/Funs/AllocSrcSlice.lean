-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
import Rust.Std.Extra.Cow
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

variable [X : Ext]

/-- Trait implementation: [alloc::slice::{impl core::borrow::Borrow<[T]> for alloc::vec::Vec<T>}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.chain_relay.alloc.vec.Vec.Insts.CoreBorrowBorrowSlice (T : Type) (A : Type) :
  core.borrow.Borrow (alloc.vec.Vec T) (Slice T) := {
  borrow := alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow A
}

/-- Trait implementation: [alloc::slice::{impl alloc::borrow::ToOwned<alloc::vec::Vec<T>> for [T]}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.chain_relay.Slice.Insts.AllocBorrowToOwnedVec {T : Type} (corecloneCloneInst :
  core.clone.Clone T) : alloc.borrow.ToOwned (Slice T) (alloc.vec.Vec T) := {
  coreborrowBorrowInst := alloc.vec.Vec.Insts.CoreBorrowBorrowSlice T Global
  to_owned := Slice.Insts.AllocBorrowToOwnedVec.to_owned corecloneCloneInst
}

end chain_relay
