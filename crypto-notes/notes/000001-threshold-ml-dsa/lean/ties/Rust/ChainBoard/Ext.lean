-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainBoard.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

/-- The calls that leave the translated code. -/
class Ext extends toVarveKeys : varve_keys.Ext where
  /-- chain_prepared::hash::head -/
  hash_head : Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- chain_prepared::hash::bundle -/
  hash_bundle : Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- chain_prepared::hash::signing -/
  hash_signing : Array Std.U8 32#usize → Result (Array Std.U8 32#usize)
  /-- chain_prepared::hash::secret -/
  hash_secret : Array Std.U8 32#usize → Result (Array Std.U8 64#usize)

variable [X : Ext]

def _root_.chain_prepared.hash.head := @X.hash_head

def _root_.chain_prepared.hash.bundle := @X.hash_bundle

def _root_.chain_prepared.hash.signing := @X.hash_signing

def _root_.chain_prepared.hash.secret := @X.hash_secret

end chain_prepared
