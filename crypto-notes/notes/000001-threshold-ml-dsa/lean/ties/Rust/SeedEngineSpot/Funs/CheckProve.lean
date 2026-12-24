-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineSpot.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::check::prove::RINGS]
    Source: 'seed-engine/src/check/prove.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.check.prove.RINGS : Array program.Ring 6#usize :=
  Array.make 6#usize [
    program.Ring.K, program.Ring.F, program.Ring.P26, program.Ring.L 17#usize,
    program.Ring.L 22#usize, program.Ring.Large6
    ]

/-- [seed_engine::check::prove::COUNT]
    Source: 'seed-engine/src/check/prove.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.check.prove.COUNT : Std.Usize := 6#usize

end seed_engine
