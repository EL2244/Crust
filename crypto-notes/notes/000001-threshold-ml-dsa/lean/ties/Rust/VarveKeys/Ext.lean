-- Written by code/translate.sh from the crate varve-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.VarveKeys.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace varve_keys

/-- The calls that leave the translated code. -/
class Ext extends varve.Ext where
  /-- varve_keys::hash::shown -/
  hash_shown : Array Std.U8 48#usize → Array Std.U8 48#usize → Result (Array Std.U8 48#usize)
  /-- varve_keys::hash::matrix_entry -/
  hash_matrix_entry : Slice Std.U8 → Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U16)
  /-- varve_keys::hash::batch -/
  hash_batch : Array Std.U8 48#usize → Std.Usize → Array Std.U8 16#usize → Result (Array Std.U8 48#usize)
  /-- varve_keys::hash::keys_root -/
  hash_keys_root : Array Std.U8 48#usize → Array Std.U8 48#usize → Array Std.U8 48#usize → Result (Array Std.U8 48#usize)
  /-- varve_keys::hash::key_leaf -/
  hash_key_leaf : Array Std.U8 48#usize → Std.Usize → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve_keys::hash::go -/
  hash_go : Array Std.U8 48#usize → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve_keys::hash::read -/
  hash_read : Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- varve_keys::hash::tag -/
  hash_tag : Array Std.U8 48#usize → Std.Usize → Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Array Std.U8 32#usize → Result (Array Std.U8 32#usize)
  /-- varve_keys::hash::mask -/
  hash_mask : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- varve_keys::hash::reject -/
  hash_reject : Array Std.U8 48#usize → Std.Usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- varve_keys::hash::key_hash -/
  hash_key_hash : Slice Std.U8 → Result (Array Std.U8 32#usize)

variable [X : Ext]

def _root_.varve_keys.hash.shown := @X.hash_shown

def _root_.varve_keys.hash.matrix_entry := @X.hash_matrix_entry

def _root_.varve_keys.hash.batch := @X.hash_batch

def _root_.varve_keys.hash.keys_root := @X.hash_keys_root

def _root_.varve_keys.hash.key_leaf := @X.hash_key_leaf

def _root_.varve_keys.hash.go := @X.hash_go

def _root_.varve_keys.hash.read := @X.hash_read

def _root_.varve_keys.hash.tag := @X.hash_tag

def _root_.varve_keys.hash.mask := @X.hash_mask

def _root_.varve_keys.hash.reject := @X.hash_reject

def _root_.varve_keys.hash.key_hash := @X.hash_key_hash

end varve_keys
