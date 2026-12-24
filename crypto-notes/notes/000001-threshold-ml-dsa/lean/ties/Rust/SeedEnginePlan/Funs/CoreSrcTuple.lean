-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.Std.Extra.TripleEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait implementation: [core::tuple::{impl core::cmp::PartialEq<(V, U, T)> for (V, U, T)}]
    Source: 'core/src/tuple.rs' -/
@[reducible]
def _root_.seed_engine.TupleVUT.Insts.CoreCmpPartialEqTupleVUT {V : Type} {U : Type} {T : Type}
  (cmpPartialEqInst : core.cmp.PartialEq V V) (cmpPartialEqInst1 :
  core.cmp.PartialEq U U) (cmpPartialEqInst2 : core.cmp.PartialEq T T) :
  core.cmp.PartialEq (V × U × T) (V × U × T) := {
  eq := TupleVUT.Insts.CoreCmpPartialEqTupleVUT.eq cmpPartialEqInst
    cmpPartialEqInst1 cmpPartialEqInst2
  ne := TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne cmpPartialEqInst
    cmpPartialEqInst1 cmpPartialEqInst2
}

end seed_engine
