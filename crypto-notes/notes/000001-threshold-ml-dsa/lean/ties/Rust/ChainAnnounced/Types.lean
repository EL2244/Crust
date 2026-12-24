-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.ChainBoard.Funs
import Rust.ChainRelay.Funs
import Rust.ChainFields.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_fields

variable [X : chain_fields.Ext]

/-- [chain_prepared::layout::Announced]
    Source: 'prepared/src/layout.rs' -/
@[reducible]
def _root_.chain_fields.layout.Announced := chain_relay.layout.Lists

end chain_fields
