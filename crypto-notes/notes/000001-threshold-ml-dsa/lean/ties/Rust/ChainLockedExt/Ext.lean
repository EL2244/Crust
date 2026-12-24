-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLockedExt.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked_ext

/-- The calls that leave the translated code. -/
class Ext extends toChain : chain_core.Ext, toChainRelay : chain_relay.Ext where


variable [X : Ext]

end chain_locked_ext
