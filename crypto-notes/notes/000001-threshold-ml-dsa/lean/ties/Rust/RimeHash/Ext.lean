-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeHash.Types
import Rust.Gauss.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_hash

/-- The calls that leave the translated code. -/
class Ext extends gauss.Ext where


variable [X : Ext]

end rime_hash
