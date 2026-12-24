-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- Trait implementation: [bytes::bytes::{impl core::cmp::PartialEq<bytes::bytes::Bytes> for bytes::bytes::Bytes}]
    Source: 'bytes/src/bytes.rs' -/
@[reducible]
impl_def bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes : core.cmp.PartialEq
  bytes.bytes.Bytes bytes.bytes.Bytes := {
  eq := bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq
  ne := core.cmp.PartialEq.ne.trait_default
    bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes
}

end chain_locked
