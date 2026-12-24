-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineAccount.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::account::MOST]
    Source: 'seed-engine/src/firm/account.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.account.MOST : Result Std.Usize := 1#usize <<< 18#i32

/-- [seed_engine::firm::account::MOST_BYTES]
    Source: 'seed-engine/src/firm/account.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.account.MOST_BYTES : Result Std.Usize := 1#usize <<< 18#i32

/-- [seed_engine::firm::account::MOST_VIEWS]
    Source: 'seed-engine/src/firm/account.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.account.MOST_VIEWS : Result Std.Usize := 1#usize <<< 10#i32

/-- [seed_engine::firm::account::STACK]
    Source: 'seed-engine/src/firm/account.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.firm.account.STACK : Result Std.Usize := 1#usize <<< 19#i32

end seed_engine
