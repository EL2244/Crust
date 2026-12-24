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

/-- [seed_engine::program::covering::{seed_engine::program::Plan}::serves]:
    Source: 'seed-engine/src/program/covering.rs' -/
def _root_.seed_engine.program.covering.Plan.serves
  (self : program.Plan) (keys1 : keys.Keys) : Result Bool := do
  let b ← program.sealed.Plan.guarded_as self keys1
  if b
  then
    let b1 ← alloc.vec.Vec.is_empty Global keys1.tag.digest
    let b2 ← keys.Terms.Insts.CoreCmpPartialEqTerms.eq self.terms keys1.terms
    if b2
    then
      if self.covered = (¬ b1)
      then ok (keys1.tag.signers = 0#u32)
      else ok false
    else ok false
  else ok false

end seed_engine
