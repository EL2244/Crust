-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

/-- The calls that leave the translated code. -/
class Ext where
  /-- chain_core::hash::committee -/
  hash_committee : Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- chain_core::hash::header -/
  hash_header : Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- chain_core::ext::verify -/
  ext_verify : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- chain_core::hash::data -/
  hash_data : Slice Std.U8 → Result (Array Std.U8 48#usize)

variable [X : Ext]

def _root_.chain_core.hash.committee := @X.hash_committee

def _root_.chain_core.hash.header := @X.hash_header

def _root_.chain_core.ext.verify := @X.ext_verify

def _root_.chain_core.hash.data := @X.hash_data

end chain_core
