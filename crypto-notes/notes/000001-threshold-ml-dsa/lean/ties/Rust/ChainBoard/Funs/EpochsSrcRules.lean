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

/-- [chain_epochs::rules::{chain_epochs::rules::Params}::room]:
    Source: 'epochs/src/rules.rs' -/
def _root_.chain_prepared.chain_epochs.rules.Params.room
  (self : chain_epochs.rules.Params) (height : Std.U64) :
  Result Std.Usize
  := do
  let i ← height % self.length
  let i1 ← i + self.quiet
  if i1 >= self.length
  then ok 0#usize
  else ok self.max_items

end chain_prepared
