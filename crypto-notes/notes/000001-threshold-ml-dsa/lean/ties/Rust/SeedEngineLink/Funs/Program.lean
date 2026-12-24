-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineLink.Types
import Rust.SeedEngineLink.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- Trait implementation: [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Tie> for seed_engine::program::Tie}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Tie.Insts.CoreCmpPartialEqTie : core.cmp.PartialEq program.Tie
  program.Tie := {
  eq := program.Tie.Insts.CoreCmpPartialEqTie.eq
}

/-- [seed_engine::program::{impl core::cmp::PartialEq<seed_engine::program::Factors> for seed_engine::program::Factors}::eq]:
    Source: 'seed-engine/src/program.rs' -/
def _root_.seed_engine.program.Factors.Insts.CoreCmpPartialEqFactors.eq
  (self : program.Factors) (other : program.Factors) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | program.Factors.Direct __self_0 __self_1 =>
      match other with
      | program.Factors.Direct __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqU32.eq __self_1 __arg1_1)
        if b
        then program.Tie.Insts.CoreCmpPartialEqTie.eq __self_0 __arg1_0
        else ok false
      | program.Factors.Given _ => fail panic
    | program.Factors.Given __self_0 =>
      match other with
      | program.Factors.Direct _ _ => fail panic
      | program.Factors.Given __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

end seed_engine
