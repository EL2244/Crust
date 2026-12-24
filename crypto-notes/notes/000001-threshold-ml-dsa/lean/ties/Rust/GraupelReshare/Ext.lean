-- Written by code/translate.sh from the crate graupel-reshare. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelReshare.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_reshare

/-- The calls that leave the translated code. -/
class Ext extends graupel.Ext where
  /-- graupel_reshare::ext::public_key -/
  ext_public_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- graupel_reshare::ext::valid_key -/
  ext_valid_key : Slice Std.U8 → Result Bool
  /-- graupel_reshare::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- graupel_reshare::ext::decapsulate -/
  ext_decapsulate : Array Std.U8 64#usize → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))
  /-- graupel_reshare::hash::committee -/
  hash_committee : Std.U8 → Std.U64 → Slice (alloc.vec.Vec Std.U8) → Result (Array Std.U8 64#usize)
  /-- graupel_reshare::hash::reshare_task -/
  hash_reshare_task : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel_reshare::hash::reshare_id -/
  hash_reshare_id : Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel_reshare::hash::reshare_view -/
  hash_reshare_view : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel_reshare::hash::reshare_handle -/
  hash_reshare_handle : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel_reshare::hash::reshare_weights -/
  hash_reshare_weights : Array Std.U8 64#usize → Slice Std.U8 → Std.Usize → Result (alloc.vec.Vec Std.U8)
  /-- graupel_reshare::hash::stored_pair_key -/
  hash_stored_pair_key : Slice Std.U8 → Array Std.U8 64#usize → Std.Usize → Std.Usize → Result (Array Std.U8 32#usize)
  /-- graupel_reshare::hash::record -/
  hash_record : Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel_reshare::hash::reshare_coin_key -/
  hash_reshare_coin_key : Slice Std.U8 → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  /-- graupel_reshare::hash::reshare_draw -/
  hash_reshare_draw : Slice Std.U8 → Std.Usize → Slice Std.U8 → Slice Std.U8 → Std.Usize → Array Std.U8 64#usize → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  /-- graupel_reshare::hash::pair_key_part -/
  hash_pair_key_part : Slice Std.U8 → Std.Usize → Std.Usize → Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- graupel_reshare::hash::echo -/
  hash_echo : Slice Std.U8 → Array Std.U8 64#usize → Std.Usize → Std.Usize → Slice Std.U8 → Std.Usize → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- graupel_reshare::hash::reshare_point -/
  hash_reshare_point : Slice Std.U8 → Array Std.U8 64#usize → Std.Usize → Std.Usize → Slice Std.U8 → Std.Usize → Std.Usize → Std.U64 → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))

variable [X : Ext]

def _root_.graupel_reshare.ext.public_key := @X.ext_public_key

def _root_.graupel_reshare.ext.valid_key := @X.ext_valid_key

def _root_.graupel_reshare.ext.encapsulate := @X.ext_encapsulate

def _root_.graupel_reshare.ext.decapsulate := @X.ext_decapsulate

def _root_.graupel_reshare.hash.committee := @X.hash_committee

def _root_.graupel_reshare.hash.reshare_task := @X.hash_reshare_task

def _root_.graupel_reshare.hash.reshare_id := @X.hash_reshare_id

def _root_.graupel_reshare.hash.reshare_view := @X.hash_reshare_view

def _root_.graupel_reshare.hash.reshare_handle := @X.hash_reshare_handle

def _root_.graupel_reshare.hash.reshare_weights := @X.hash_reshare_weights

def _root_.graupel_reshare.hash.stored_pair_key := @X.hash_stored_pair_key

def _root_.graupel_reshare.hash.record := @X.hash_record

def _root_.graupel_reshare.hash.reshare_coin_key := @X.hash_reshare_coin_key

def _root_.graupel_reshare.hash.reshare_draw := @X.hash_reshare_draw

def _root_.graupel_reshare.hash.pair_key_part := @X.hash_pair_key_part

def _root_.graupel_reshare.hash.echo := @X.hash_echo

def _root_.graupel_reshare.hash.reshare_point := @X.hash_reshare_point

end graupel_reshare
