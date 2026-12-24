-- Written by code/translate.sh from the crate chain-links. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLinks.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_links

/-- The calls that leave the translated code. -/
class Ext extends chain_handshake.Ext where


variable [X : Ext]

end chain_links
