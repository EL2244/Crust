-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
import Rust.Std.Extra.Orders
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait implementation: [core::tuple::{impl core::cmp::Eq for (V, U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
impl_def TupleVUT.Insts.CoreCmpEq {V : Type} {U : Type} {T : Type} (cmpEqInst :
  core.cmp.Eq V) (cmpEqInst1 : core.cmp.Eq U) (cmpEqInst2 : core.cmp.Eq T) :
  core.cmp.Eq (V × U × T) := {
  partialEqInst := TupleVUT.Insts.CoreCmpPartialEqTupleVUT
    cmpEqInst.partialEqInst cmpEqInst1.partialEqInst cmpEqInst2.partialEqInst
  assert_fields_are_eq := core.cmp.Eq.assert_fields_are_eq.trait_default
    (TupleVUT.Insts.CoreCmpEq cmpEqInst cmpEqInst1 cmpEqInst2)
}

/-- Trait implementation: [core::tuple::{impl core::cmp::PartialOrd<(V, U, T)> for (V, U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.seed_engine.TupleVUT.Insts.CoreCmpPartialOrdTupleVUT {V : Type} {U : Type} {T : Type}
  (cmpPartialOrdInst : core.cmp.PartialOrd V V) (cmpPartialOrdInst1 :
  core.cmp.PartialOrd U U) (cmpPartialOrdInst2 : core.cmp.PartialOrd T T) :
  core.cmp.PartialOrd (V × U × T) (V × U × T) := {
  partialEqInst := TupleVUT.Insts.CoreCmpPartialEqTupleVUT
    cmpPartialOrdInst.partialEqInst cmpPartialOrdInst1.partialEqInst
    cmpPartialOrdInst2.partialEqInst
  partial_cmp := TupleVUT.Insts.CoreCmpPartialOrdTupleVUT.partial_cmp
    cmpPartialOrdInst cmpPartialOrdInst1 cmpPartialOrdInst2
}

/-- Trait implementation: [core::tuple::{impl core::cmp::Ord for (V, U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
impl_def TupleVUT.Insts.CoreCmpOrd {V : Type} {U : Type} {T : Type} (cmpOrdInst
  : core.cmp.Ord V) (cmpOrdInst1 : core.cmp.Ord U) (cmpOrdInst2 : core.cmp.Ord
  T) : core.cmp.Ord (V × U × T) := {
  eqInst := TupleVUT.Insts.CoreCmpEq cmpOrdInst.eqInst cmpOrdInst1.eqInst
    cmpOrdInst2.eqInst
  partialOrdInst := TupleVUT.Insts.CoreCmpPartialOrdTupleVUT
    cmpOrdInst.partialOrdInst cmpOrdInst1.partialOrdInst
    cmpOrdInst2.partialOrdInst
  cmp := TupleVUT.Insts.CoreCmpOrd.cmp cmpOrdInst cmpOrdInst1 cmpOrdInst2
  max := core.cmp.Ord.max.trait_default (TupleVUT.Insts.CoreCmpOrd cmpOrdInst
    cmpOrdInst1 cmpOrdInst2)
  min := core.cmp.Ord.min.trait_default (TupleVUT.Insts.CoreCmpOrd cmpOrdInst
    cmpOrdInst1 cmpOrdInst2)
}

end seed_engine
