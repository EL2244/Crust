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

/-- [chain_scheme::keys::{impl core::clone::Clone for chain_scheme::keys::Signature}::clone]:
    Source: 'scheme/src/keys.rs' -/
def _root_.chain_locked.chain_scheme.keys.Signature.Insts.CoreCloneClone.clone
  (self : chain_scheme.keys.Signature) :
  Result chain_scheme.keys.Signature
  := do
  let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone self
  ok b

/-- Trait implementation: [chain_scheme::keys::{impl core::clone::Clone for chain_scheme::keys::Signature}]
    Source: 'scheme/src/keys.rs' -/
@[reducible]
def _root_.chain_locked.chain_scheme.keys.Signature.Insts.CoreCloneClone : core.clone.Clone
  chain_scheme.keys.Signature := {
  clone := chain_scheme.keys.Signature.Insts.CoreCloneClone.clone
}

/-- [chain_scheme::keys::{chain_scheme::keys::Signature}::new]:
    Source: 'scheme/src/keys.rs' -/
def _root_.chain_locked.chain_scheme.keys.Signature.new
  (bytes1 : bytes.bytes.Bytes) :
  Result (Option chain_scheme.keys.Signature)
  := do
  let i ← bytes.bytes.Bytes.len bytes1
  core.bool.Bool.then_some (i = chain_core.SIGNATURE) bytes1

/-- [chain_scheme::keys::{impl core::convert::AsRef<[u8]> for chain_scheme::keys::Signature}::as_ref]:
    Source: 'scheme/src/keys.rs' -/
def _root_.chain_locked.chain_scheme.keys.Signature.Insts.CoreConvertAsRefSliceU8.as_ref
  (self : chain_scheme.keys.Signature) : Result (Slice Std.U8) := do
  bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref self

end chain_locked
