-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.ChainLocked.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : chain_locked.Ext]

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_run::{closure}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_run.closure := Unit

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::drop_calls::{closure}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.drop_calls.closure := Unit

/-- [chain_locked::prepare::wire::{chain_locked::prepare::wire::Pipe}::clear::{closure}]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Pipe.clear.closure := Unit

end chain_locked
