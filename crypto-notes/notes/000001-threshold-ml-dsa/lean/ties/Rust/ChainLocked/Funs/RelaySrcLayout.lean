-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_relay::layout::NOBODY]
    Source: 'relay/src/layout.rs' -/
@[global_simps, irreducible]
def _root_.chain_locked.chain_relay.layout.NOBODY : Std.U32 := core.num.U32.MAX

end chain_locked
