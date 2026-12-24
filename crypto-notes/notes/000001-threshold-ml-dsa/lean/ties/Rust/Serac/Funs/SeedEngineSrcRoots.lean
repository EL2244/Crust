-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [seed_engine::roots::SPARES]
    Source: 'seed-engine/src/roots.rs' -/
@[global_simps, irreducible]
def _root_.serac.seed_engine.roots.SPARES : Std.Usize := 8#usize

end serac
