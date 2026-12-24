-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWiderBoundHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider_bound_hash

/-- The calls that leave the translated code. -/
class Ext where
  [toAllLive : all_live.Ext]
  [toRime : rime.Ext]

attribute [instance_reducible, instance] Ext.toAllLive Ext.toRime

variable [X : Ext]

end rime_wider_bound_hash
