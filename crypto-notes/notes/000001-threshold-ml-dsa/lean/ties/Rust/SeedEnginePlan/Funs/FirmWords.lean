-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
import Rust.SeedEnginePlan.Funs.FirmPads
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::words::{impl core::clone::Clone for seed_engine::firm::words::Ask}::clone]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Ask.Insts.CoreCloneClone.clone
  (self : firm.words.Ask) : Result firm.words.Ask := do
  ok self

/-- [seed_engine::firm::words::{impl core::cmp::PartialEq<seed_engine::firm::words::Ask> for seed_engine::firm::words::Ask}::eq]:
    Source: 'seed-engine/src/firm/words.rs' -/
def _root_.seed_engine.firm.words.Ask.Insts.CoreCmpPartialEqAsk.eq
  (self : firm.words.Ask) (other : firm.words.Ask) : Result Bool := do
  let b ← firm.pads.Class.Insts.CoreCmpPartialEqClass.eq self.class other.class
  if b
  then
    if self.count = other.count
    then
      Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize
        core.cmp.PartialEqUsize self.slots other.slots
    else ok false
  else ok false

end seed_engine
