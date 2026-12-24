-- Written by code/translate.sh from the crate nilas-root. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NilasRoot.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas_root

/-- The calls that leave the translated code. -/
class Ext extends nilas.Ext where


variable [X : Ext]

end nilas_root
