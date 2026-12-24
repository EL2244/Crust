-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

/-- The calls that leave the translated code. -/
class Ext where
  /-- graupel::hash::key_id -/
  hash_key_id : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::task -/
  hash_task : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::matrix -/
  hash_matrix : Array Std.U8 32#usize → Result mldsa.ring.Matrix
  /-- graupel::hash::h -/
  hash_h : Slice Std.U8 → Result (Array Std.U8 256#usize)
  /-- graupel::hash::coin -/
  hash_coin : Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::coin_piece -/
  hash_coin_piece : Array Std.U8 64#usize → Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::commit_coin -/
  hash_commit_coin : Array Std.U8 64#usize → Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::report -/
  hash_report : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::view_mask -/
  hash_view_mask : Array Std.U8 64#usize → Std.U8 → Slice Std.U8 → Std.Usize → Result (Array Std.U8 48#usize)
  /-- graupel::hash::opening_view -/
  hash_opening_view : Array Std.U8 64#usize → Slice Std.U8 → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- graupel::hash::view_bodies -/
  hash_view_bodies : Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::commit_w -/
  hash_commit_w : Array Std.U8 64#usize → Std.Usize → Std.U8 → Slice Std.U8 → Result ((Array Std.U8 64#usize) × (zeroize.Zeroizing (alloc.vec.Vec Std.U64)))
  /-- graupel::hash::mask_z -/
  hash_mask_z : Array Std.U8 64#usize → Std.Usize → Std.U8 → Slice Std.U8 → Std.U64 → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  /-- graupel::ext::signature -/
  ext_signature : Array Std.U8 1952#usize → Array Std.U8 64#usize → Array Std.U8 48#usize → Slice Std.I64 → Slice Std.I64 → Result (Option (alloc.vec.Vec Std.U8))
  /-- graupel::hash::ciphertext -/
  hash_ciphertext : Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::lock_ciphertexts -/
  hash_lock_ciphertexts : Array Std.U8 64#usize → Array (Array Std.U8 64#usize) 5#usize → Result (Array Std.U8 64#usize)
  /-- graupel::hash::ciphertext_half -/
  hash_ciphertext_half : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::streams -/
  hash_streams : Array Std.U8 48#usize → Std.Usize → Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U16)
  /-- graupel::hash::session -/
  hash_session : Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- graupel::hash::batch -/
  hash_batch : Array Std.U8 64#usize → Slice (Array Std.U8 64#usize) → Result (Array Std.U8 64#usize)
  /-- graupel::hash::view_openers -/
  hash_view_openers : Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::view_values -/
  hash_view_values : Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel::hash::block_id -/
  hash_block_id : Array Std.U8 64#usize → Std.Usize → Result (Array Std.U8 48#usize)
  /-- graupel::hash::lock_matrix -/
  hash_lock_matrix : Array Std.U8 64#usize → Std.Usize → Slice Std.U8 → Std.Usize → Option Std.Usize → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  /-- graupel::hash::draw -/
  hash_draw : Slice Std.U8 → Std.U8 → Slice Std.U8 → Slice Std.U8 → Std.Usize → Array Std.U8 64#usize → Option (Array Std.U8 64#usize) → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  /-- graupel::hash::pad -/
  hash_pad : Slice Std.U8 → Slice Std.U8 → Std.U8 → Std.U8 → Array Std.U8 64#usize → Std.Usize → Option (Array Std.U8 64#usize) → Std.Usize → Std.U64 → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  /-- graupel::hash::view_key -/
  hash_view_key : Slice Std.U8 → Std.U8 → Std.U8 → Array Std.U8 64#usize → Std.U8 → Result (Array Std.U8 32#usize)

variable [X : Ext]

def _root_.graupel.hash.key_id := @X.hash_key_id

def _root_.graupel.hash.task := @X.hash_task

def _root_.graupel.hash.matrix := @X.hash_matrix

def _root_.graupel.hash.h := @X.hash_h

def _root_.graupel.hash.coin := @X.hash_coin

def _root_.graupel.hash.coin_piece := @X.hash_coin_piece

def _root_.graupel.hash.commit_coin := @X.hash_commit_coin

def _root_.graupel.hash.report := @X.hash_report

def _root_.graupel.hash.view_mask := @X.hash_view_mask

def _root_.graupel.hash.opening_view := @X.hash_opening_view

def _root_.graupel.hash.view_bodies := @X.hash_view_bodies

def _root_.graupel.hash.commit_w := @X.hash_commit_w

def _root_.graupel.hash.mask_z := @X.hash_mask_z

def _root_.graupel.ext.signature := @X.ext_signature

def _root_.graupel.hash.ciphertext := @X.hash_ciphertext

def _root_.graupel.hash.lock_ciphertexts := @X.hash_lock_ciphertexts

def _root_.graupel.hash.ciphertext_half := @X.hash_ciphertext_half

def _root_.graupel.hash.streams := @X.hash_streams

def _root_.graupel.hash.session := @X.hash_session

def _root_.graupel.hash.batch := @X.hash_batch

def _root_.graupel.hash.view_openers := @X.hash_view_openers

def _root_.graupel.hash.view_values := @X.hash_view_values

def _root_.graupel.hash.block_id := @X.hash_block_id

def _root_.graupel.hash.lock_matrix := @X.hash_lock_matrix

def _root_.graupel.hash.draw := @X.hash_draw

def _root_.graupel.hash.pad := @X.hash_pad

def _root_.graupel.hash.view_key := @X.hash_view_key

end graupel
