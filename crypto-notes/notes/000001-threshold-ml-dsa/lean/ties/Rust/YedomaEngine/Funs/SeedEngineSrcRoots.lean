-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [seed_engine::roots::SPARES]
    Source: 'seed-engine/src/roots.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.seed_engine.roots.SPARES : Std.Usize := 8#usize

end yedoma
