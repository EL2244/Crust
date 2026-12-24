-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::fp::P]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.P := Array Std.U32 26#usize

/-- [seed_engine::fp::Sum]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Sum := Array Std.U32 56#usize

/-- [seed_engine::fp::Padded]
    Source: 'seed-engine/src/fp.rs' -/
@[reducible]
def _root_.seed_engine.fp.Padded := Array Std.U32 40#usize

end seed_engine
