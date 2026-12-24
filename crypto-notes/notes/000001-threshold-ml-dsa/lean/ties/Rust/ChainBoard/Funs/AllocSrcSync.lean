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

/-- Trait implementation: [alloc::sync::{impl core::clone::Clone for alloc::sync::Arc<T>}]
    Source: 'alloc/src/sync.rs' -/
@[reducible]
def _root_.chain_prepared.alloc.sync.Arc.Insts.CoreCloneClone (T : Type) {A : Type}
  (coreallocAllocatorCloneInst : core.alloc.AllocatorClone A) :
  core.clone.Clone (alloc.sync.Arc T) := {
  clone := alloc.sync.Arc.Insts.CoreCloneClone.clone
    coreallocAllocatorCloneInst
}

end chain_prepared
