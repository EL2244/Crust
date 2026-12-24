-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- Trait implementation: [seed_engine::program::{impl core::marker::Copy for seed_engine::program::Wire}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.yedoma.seed_engine.program.Wire.Insts.CoreMarkerCopy : core.marker.Copy
  seed_engine.program.Wire := {
  cloneInst := seed_engine.program.Wire.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::program::{impl core::marker::Copy for seed_engine::program::Public}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.yedoma.seed_engine.program.Public.Insts.CoreMarkerCopy : core.marker.Copy
  seed_engine.program.Public := {
  cloneInst := seed_engine.program.Public.Insts.CoreCloneClone
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Check> for seed_engine::program::Check}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.yedoma.seed_engine.program.Check.Insts.CoreCmpPartialEqCheck.eq
  (self : seed_engine.program.Check) (other : seed_engine.program.Check) :
  Result Bool
  := do
  ok (self = other)

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Check> for seed_engine::program::Check}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
impl_def seed_engine.program.Check.Insts.CoreCmpPartialEqCheck :
  core.cmp.PartialEq seed_engine.program.Check seed_engine.program.Check := {
  eq := seed_engine.program.Check.Insts.CoreCmpPartialEqCheck.eq
  ne := core.cmp.PartialEq.ne.trait_default
    seed_engine.program.Check.Insts.CoreCmpPartialEqCheck
}

/-- [seed_engine::program::NONE]
    Source: 'seed-engine/src/program.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.seed_engine.program.NONE : Std.U32 := core.num.U32.MAX

end yedoma
