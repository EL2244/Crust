-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- Trait implementation: [seed_engine::program::{impl core::marker::Copy for seed_engine::program::Wire}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.nunatak_cores.seed_engine.program.Wire.Insts.CoreMarkerCopy : core.marker.Copy
  seed_engine.program.Wire := {
  cloneInst := seed_engine.program.Wire.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::program::{impl core::marker::Copy for seed_engine::program::Public}]
    Source: 'seed-engine/src/program.rs' -/
@[reducible]
def _root_.nunatak_cores.seed_engine.program.Public.Insts.CoreMarkerCopy : core.marker.Copy
  seed_engine.program.Public := {
  cloneInst := seed_engine.program.Public.Insts.CoreCloneClone
}

end nunatak_cores
