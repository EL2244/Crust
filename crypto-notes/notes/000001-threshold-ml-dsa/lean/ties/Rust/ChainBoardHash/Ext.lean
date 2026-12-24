-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoardHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared_hash

/-- The calls that leave the translated code. -/
class Ext extends toVarveKeys : varve_keys.Ext where


variable [X : Ext]

end chain_prepared_hash
