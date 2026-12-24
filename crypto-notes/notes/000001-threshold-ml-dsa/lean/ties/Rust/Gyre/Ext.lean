-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

/-- The calls that leave the translated code. -/
class Ext where
  /-- gyre::hash::digest -/
  hash_digest : Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- gyre::ext::KEM_BYTES -/
  ext_KEM_BYTES : Result Std.Usize
  /-- gyre::hash::view -/
  hash_view : Array Std.U8 64#usize → Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- gyre::hash::sign_coins -/
  hash_sign_coins : Array Std.U8 32#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- gyre::hash::link_coins -/
  hash_link_coins : Array Std.U8 64#usize → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- gyre::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- gyre::hash::give_pad -/
  hash_give_pad : Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result field.Shares
  /-- gyre::hash::tag -/
  hash_tag : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- gyre::hash::challenge -/
  hash_challenge : Array Std.U8 64#usize → Result (Array Std.U32 16#usize)
  /-- gyre::hash::pads -/
  hash_pads : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Array Std.U8 64#usize → Std.U32 → Std.Usize → Result field.Shares
  /-- gyre::hash::spare_mask -/
  hash_spare_mask : Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Std.U32 → Std.U32 → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- gyre::hash::key_mask -/
  hash_key_mask : Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Std.U32 → Std.U32 → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- gyre::hash::key_name -/
  hash_key_name : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result (Array Std.U8 64#usize)
  /-- gyre::ext::decapsulate -/
  ext_decapsulate : Array Std.U8 64#usize → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))
  /-- gyre::hash::points -/
  hash_points : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Std.Usize → Result field.Shares
  /-- gyre::hash::tag_key -/
  hash_tag_key : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result (Array Std.U8 32#usize)
  /-- gyre::hash::pad_half -/
  hash_pad_half : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result (Array Std.U8 32#usize)
  /-- gyre::hash::dealt_key -/
  hash_dealt_key : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result (Array Std.U8 32#usize)
  /-- gyre::hash::spare_coins -/
  hash_spare_coins : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result (Array Std.U8 32#usize)
  /-- gyre::hash::link_kem_seed -/
  hash_link_kem_seed : Array Std.U8 64#usize → Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  /-- gyre::ext::valid_key -/
  ext_valid_key : Slice Std.U8 → Result Bool
  /-- gyre::hash::session_seed -/
  hash_session_seed : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U32 → Result (Array Std.U8 32#usize)
  /-- gyre::hash::hedge -/
  hash_hedge : Array Std.U8 64#usize → Std.U64 → Result (Array Std.U8 64#usize)
  /-- gyre::ext::kem_key -/
  ext_kem_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- gyre::hash::link_seed -/
  hash_link_seed : Array Std.U8 32#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  /-- gyre::hash::batch_seed -/
  hash_batch_seed : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- gyre::hash::nonce -/
  hash_nonce : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- gyre::hash::spare_seed -/
  hash_spare_seed : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- gyre::hash::hedge_seed -/
  hash_hedge_seed : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)

variable [X : Ext]

def _root_.gyre.hash.digest := @X.hash_digest

def _root_.gyre.ext.KEM_BYTES := @X.ext_KEM_BYTES

def _root_.gyre.hash.view := @X.hash_view

def _root_.gyre.hash.sign_coins := @X.hash_sign_coins

def _root_.gyre.hash.link_coins := @X.hash_link_coins

def _root_.gyre.ext.encapsulate := @X.ext_encapsulate

def _root_.gyre.hash.give_pad := @X.hash_give_pad

def _root_.gyre.hash.tag := @X.hash_tag

def _root_.gyre.hash.challenge := @X.hash_challenge

def _root_.gyre.hash.pads := @X.hash_pads

def _root_.gyre.hash.spare_mask := @X.hash_spare_mask

def _root_.gyre.hash.key_mask := @X.hash_key_mask

def _root_.gyre.hash.key_name := @X.hash_key_name

def _root_.gyre.ext.decapsulate := @X.ext_decapsulate

def _root_.gyre.hash.points := @X.hash_points

def _root_.gyre.hash.tag_key := @X.hash_tag_key

def _root_.gyre.hash.pad_half := @X.hash_pad_half

def _root_.gyre.hash.dealt_key := @X.hash_dealt_key

def _root_.gyre.hash.spare_coins := @X.hash_spare_coins

def _root_.gyre.hash.link_kem_seed := @X.hash_link_kem_seed

def _root_.gyre.ext.valid_key := @X.ext_valid_key

def _root_.gyre.hash.session_seed := @X.hash_session_seed

def _root_.gyre.hash.hedge := @X.hash_hedge

def _root_.gyre.ext.kem_key := @X.ext_kem_key

def _root_.gyre.hash.link_seed := @X.hash_link_seed

def _root_.gyre.hash.batch_seed := @X.hash_batch_seed

def _root_.gyre.hash.nonce := @X.hash_nonce

def _root_.gyre.hash.spare_seed := @X.hash_spare_seed

def _root_.gyre.hash.hedge_seed := @X.hash_hedge_seed

end gyre
