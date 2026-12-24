-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
import Rust.ChainBoard.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : Ext]

/-- [chain_core::KEY]
    Source: 'core/src/lib.rs' -/
@[global_simps, irreducible]
def _root_.chain_prepared.chain_core.KEY : Std.Usize := 1952#usize

end chain_prepared
