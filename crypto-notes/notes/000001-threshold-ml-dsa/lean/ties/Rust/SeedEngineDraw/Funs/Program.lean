-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineDraw.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Unit> for seed_engine::program::Unit}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def program.Unit.Insts.CoreCmpPartialEqUnit : core.cmp.PartialEq
  program.Unit program.Unit := {
  eq := program.Unit.Insts.CoreCmpPartialEqUnit.eq
  ne := core.cmp.PartialEq.ne.trait_default
    program.Unit.Insts.CoreCmpPartialEqUnit
}

end seed_engine
