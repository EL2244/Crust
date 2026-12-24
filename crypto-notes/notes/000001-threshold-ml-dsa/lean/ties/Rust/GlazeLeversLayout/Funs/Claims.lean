-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversLayout.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::claims::LANES]
    Source: 'glaze/lasting-levers/src/claims.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.claims.LANES : Std.Usize := 5#usize

end glaze_lasting_levers
