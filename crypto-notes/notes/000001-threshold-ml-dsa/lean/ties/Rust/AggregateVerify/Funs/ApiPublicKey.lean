-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.ApiPublicKey
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::api::public_key::{impl core::clone::Clone for aggregate_verify::api::public_key::PublicKey}::clone]:
    Source: 'aggregate/verify/src/api/public_key.rs' -/
def _root_.aggregate_verify.api.public_key.PublicKey.Insts.CoreCloneClone.clone
  (self : api.public_key.PublicKey) : Result api.public_key.PublicKey := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self
  ok a

/-- [aggregate_verify::api::public_key::{aggregate_verify::api::public_key::PublicKey}::as_bytes]:
    Source: 'aggregate/verify/src/api/public_key.rs' -/
def _root_.aggregate_verify.api.public_key.PublicKey.as_bytes
  (self : api.public_key.PublicKey) : Result (Array Std.U8 1952#usize) := do
  ok self

end aggregate_verify
