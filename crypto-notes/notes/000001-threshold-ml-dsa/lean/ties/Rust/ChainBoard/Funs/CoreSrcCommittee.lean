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

/-- [chain_core::committee::faults]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_prepared.chain_core.committee.faults (n : Std.Usize) : Result Std.Usize := do
  let i ← n - 1#usize
  i / 3#usize

/-- [chain_core::committee::quorum]:
    Source: 'core/src/committee.rs' -/
def _root_.chain_prepared.chain_core.committee.quorum (n : Std.Usize) : Result Std.Usize := do
  let i ← chain_core.committee.faults n
  n - i

end chain_prepared
