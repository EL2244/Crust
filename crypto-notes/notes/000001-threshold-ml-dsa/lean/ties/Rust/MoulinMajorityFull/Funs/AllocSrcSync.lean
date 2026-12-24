-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [alloc::sync::{impl core::clone::Clone for alloc::sync::Arc<T>}]
    Source: 'alloc/src/sync.rs' -/
@[reducible]
def _root_.moulin_majority_full.alloc.sync.Arc.Insts.CoreCloneClone (T : Type) {A : Type}
  (coreallocAllocatorCloneInst : core.alloc.AllocatorClone A) :
  core.clone.Clone (alloc.sync.Arc T) := {
  clone := alloc.sync.Arc.Insts.CoreCloneClone.clone
    coreallocAllocatorCloneInst
}

/-- Trait implementation: [alloc::sync::{impl core::default::Default for alloc::sync::Arc<T>}]
    Source: 'alloc/src/sync.rs' -/
@[reducible]
def _root_.moulin_majority_full.alloc.sync.Arc.Insts.CoreDefaultDefault {T : Type} (coredefaultDefaultInst
  : core.default.Default T) : core.default.Default (alloc.sync.Arc T) := {
  default := alloc.sync.Arc.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst
}

end moulin_majority_full
