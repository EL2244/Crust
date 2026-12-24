-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.SeedEngine.Funs
import Rust.SeedEngineShort.Funs
import Rust.SeedEngineRings.Funs
import Rust.SeedEnginePlan.Funs
import Rust.SeedEngineRelay.Funs
import Rust.SeedEngineDraw.Funs
import Rust.SeedEngineFirm.Funs
import Rust.SeedEngineCheck.Funs
import Rust.SeedEngineLink.Funs
import Rust.SeedEngineSlots.Funs
import Rust.SeedEngineRun.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::program::runs::Due]
    Source: 'seed-engine/src/program/runs.rs' -/
structure program.runs.Due where
  ring : program.Ring
  small : alloc.vec.Vec Std.Usize
  whole : alloc.vec.Vec Std.Usize
  blocks : alloc.vec.Vec Std.Usize
  split : Bool
  single : Std.Usize
  stands : Std.Usize

/-- [seed_engine::program::Early]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.seed_engine.program.Early := Std.Usize

end seed_engine
