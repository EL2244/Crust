-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainDesk.Types
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- Trait implementation: [bytes::bytes::{impl core::clone::Clone for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
def _root_.chain_prepared.bytes.bytes.Bytes.Insts.CoreCloneClone : core.clone.Clone bytes.bytes.Bytes
  := {
  clone := bytes.bytes.Bytes.Insts.CoreCloneClone.clone
}

end chain_prepared
