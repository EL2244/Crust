-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::rule::off]:
    Source: 'seed-engine/src/lib.rs' -/
def _root_.seed_engine.rule.off (without : Std.U64) (rules : Std.U64) : Result Bool := do
  ok false

/-- [seed_engine::rule::OWN_SALT]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.OWN_SALT : Result Std.U64 := 1#u64 <<< 19#i32

/-- [seed_engine::rule::SETUP_ECHO]
    Source: 'seed-engine/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.rule.SETUP_ECHO : Result Std.U64 := 1#u64 <<< 21#i32

end seed_engine
