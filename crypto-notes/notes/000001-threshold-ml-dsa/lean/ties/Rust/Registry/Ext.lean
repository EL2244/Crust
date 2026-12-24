-- Written by code/translate.sh from the crate aggregate-registry. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Registry.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_registry

/-- The calls that leave the translated code. -/
class Ext extends aggregate_digest.Ext where


variable [X : Ext]

end aggregate_registry
