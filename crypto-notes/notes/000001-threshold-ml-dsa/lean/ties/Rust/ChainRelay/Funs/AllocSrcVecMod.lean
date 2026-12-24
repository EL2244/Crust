-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

variable [X : Ext]

/-- Trait implementation: [alloc::vec::{impl core::cmp::PartialOrd<alloc::vec::Vec<T>> for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
impl_def alloc.vec.Vec.Insts.CoreCmpPartialOrdVec {T : Type} (A1 : Type) (A2 :
  Type) (corecmpPartialOrdInst : core.cmp.PartialOrd T T) : core.cmp.PartialOrd
  (alloc.vec.Vec T) (alloc.vec.Vec T) := {
  partialEqInst := core.cmp.PartialEqVec corecmpPartialOrdInst.partialEqInst
  partial_cmp := alloc.vec.Vec.Insts.CoreCmpPartialOrdVec.partial_cmp A1 A2
    corecmpPartialOrdInst
  lt := core.cmp.PartialOrd.lt.trait_default
    (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A1 A2 corecmpPartialOrdInst)
  le := core.cmp.PartialOrd.le.trait_default
    (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A1 A2 corecmpPartialOrdInst)
  gt := core.cmp.PartialOrd.gt.trait_default
    (alloc.vec.Vec.Insts.CoreCmpPartialOrdVec A1 A2 corecmpPartialOrdInst)
}

/-- Trait implementation: [alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}]
    Source: 'alloc/src/vec/mod.rs' -/
@[reducible]
def _root_.chain_relay.alloc.vec.Vec.Insts.CoreDefaultDefault (T : Type) : core.default.Default
  (alloc.vec.Vec T) := {
  default := alloc.vec.Vec.Insts.CoreDefaultDefault.default T
}

end chain_relay
