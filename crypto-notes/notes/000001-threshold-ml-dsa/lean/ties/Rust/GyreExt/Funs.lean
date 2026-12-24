-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreExt.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_ext

/-- [gyre::ext::KEM_BYTES]
    Source: 'gyre/src/ext.rs' -/
@[global_simps, irreducible] def _root_.gyre_ext.ext.KEM_BYTES : Std.Usize := 1568#usize

end gyre_ext
