-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEnginePlan.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::pads::{impl core::cmp::PartialEq<seed_engine::firm::pads::Class> for seed_engine::firm::pads::Class}::eq]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.Class.Insts.CoreCmpPartialEqClass.eq
  (self : firm.pads.Class) (other : firm.pads.Class) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [seed_engine::firm::pads::units]:
    Source: 'seed-engine/src/firm/pads.rs' -/
def _root_.seed_engine.firm.pads.units (n : Std.Usize) : Result Std.Usize := do
  core.num.Usize.div_ceil n 16#usize

end seed_engine
