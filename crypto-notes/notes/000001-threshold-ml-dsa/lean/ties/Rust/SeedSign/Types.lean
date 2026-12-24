-- Written by code/translate.sh from the crate varve. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.MldsaListed.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_sign

/-- [varve::ext::SigningKey]
    Source: 'varve/src/ext.rs' -/
def _root_.varve_sign.ext.SigningKey := mldsa.sign.SigningKey × mldsa.params.Set

end varve_sign
