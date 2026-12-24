-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- Trait implementation: [core::option::{impl core::marker::Copy for core::option::Option<T>}]
    Source: 'core/src/option.rs' -/
@[reducible]
def _root_.chain_prepared.core.option.Option.Insts.CoreMarkerCopy {T : Type} (markerCopyInst :
  core.marker.Copy T) : core.marker.Copy (Option T) := {
  cloneInst := core.option.Option.Insts.CoreCloneClone markerCopyInst.cloneInst
}

end chain_prepared
