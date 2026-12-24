-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLockedHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked_hash

/-- The calls that leave the translated code. -/
class Ext where
  [toChain : chain_core.Ext]
  [toFreshet : freshet.Ext]

attribute [instance_reducible, instance] Ext.toChain Ext.toFreshet

variable [X : Ext]

end chain_locked_hash
