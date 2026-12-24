-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel::table::SEED]
    Source: 'graupel/core/src/table.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.graupel.table.SEED : Std.Usize := 32#usize

end graupel_keygen
