-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.Gauss.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

/-- The calls that leave the translated code. -/
class Ext extends gauss.Ext where
  /-- rime_earned::pieces::ramp::group -/
  pieces_ramp_group : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::ramp::piece -/
  pieces_ramp_piece : Slice Std.U8 → Array Std.U8 64#usize → Std.Usize → Std.Usize → Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- rime_earned::pieces::ramp::group_key -/
  pieces_ramp_group_key : Std.U64 → Slice Std.U8 → Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_earned::pieces::ramp::noise -/
  pieces_ramp_noise : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U64 → Std.Usize → Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- rime_earned::pieces::ramp::sub_seed -/
  pieces_ramp_sub_seed : Array Std.U8 64#usize → Slice Std.U8 → Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_earned::pieces::ramp::sub_seed64 -/
  pieces_ramp_sub_seed64 : Array Std.U8 64#usize → Slice Std.U8 → Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  /-- rime_earned::pieces::ramp::run -/
  pieces_ramp_run : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 32#usize → Result (capped.wipe.Wiped (Array Std.U8 64#usize))
  /-- rime_earned::pieces::ramp::draw -/
  pieces_ramp_draw : Array Std.U8 64#usize → Slice Std.U8 → Std.U64 → Std.Usize → Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_earned::pieces::ramp::coin_commitment -/
  pieces_ramp_coin_commitment : Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::ramp::contribution -/
  pieces_ramp_contribution : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::ramp::keygen_mask -/
  pieces_ramp_keygen_mask : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.Usize → Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_earned::pieces::ramp::seal -/
  pieces_ramp_seal : Array Std.U8 32#usize → Std.Usize → Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_earned::capped::ext::identity -/
  capped_ext_identity : Array Std.U8 32#usize → Result (alloc.vec.Vec Std.U8)
  /-- rime_earned::capped::ext::sign -/
  capped_ext_sign : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Array Std.U8 32#usize → Result (Option (alloc.vec.Vec Std.U8))
  /-- rime_earned::capped::ext::verify -/
  capped_ext_verify : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- rime_earned::capped::ext::kem_public -/
  capped_ext_kem_public : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- rime_earned::capped::ext::kem_valid -/
  capped_ext_kem_valid : Slice Std.U8 → Result Bool
  /-- rime_earned::capped::ext::encaps -/
  capped_ext_encaps : Slice Std.U8 → Array Std.U8 32#usize → Result ((alloc.vec.Vec Std.U8) × (capped.wipe.Wiped (Array Std.U8 32#usize)))
  /-- rime_earned::capped::ext::decaps -/
  capped_ext_decaps : Array Std.U8 64#usize → Slice Std.U8 → Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_earned::capped::hash::shake256 -/
  capped_hash_shake256 : Slice Std.U8 → Slice Std.U8 → Result (Slice Std.U8)
  /-- rime_earned::capped::hash::labelled -/
  capped_hash_labelled : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result (Slice Std.U8)
  /-- rime_earned::capped::hash::f -/
  capped_hash_f : Array Std.U8 32#usize → Std.U8 → Std.U32 → Array Std.U8 64#usize → Slice (Array Std.U8 136#usize) → Result (Slice (Array Std.U8 136#usize))
  /-- rime_earned::pieces::labels::description -/
  pieces_labels_description : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::labels::entry -/
  pieces_labels_entry : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U8 → Std.U16 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::labels::view -/
  pieces_labels_view : Array Std.U8 64#usize → Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::labels::pair -/
  pieces_labels_pair : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U16 → Std.U16 → Array Std.U8 32#usize → Array Std.U8 32#usize → Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_earned::pieces::labels::seed_digest -/
  pieces_labels_seed_digest : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.Usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::labels::salt -/
  pieces_labels_salt : Array Std.U8 64#usize → Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 96#usize)
  /-- rime_earned::pieces::labels::opening -/
  pieces_labels_opening : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_earned::pieces::labels::key_identifier -/
  pieces_labels_key_identifier : Array Std.U8 64#usize → Array Std.U8 64#usize → Slice Std.U8 → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)

variable [X : Ext]

def _root_.rime_earned.pieces.ramp.group := @X.pieces_ramp_group

def _root_.rime_earned.pieces.ramp.piece := @X.pieces_ramp_piece

def _root_.rime_earned.pieces.ramp.group_key := @X.pieces_ramp_group_key

def _root_.rime_earned.pieces.ramp.noise := @X.pieces_ramp_noise

def _root_.rime_earned.pieces.ramp.sub_seed := @X.pieces_ramp_sub_seed

def _root_.rime_earned.pieces.ramp.sub_seed64 := @X.pieces_ramp_sub_seed64

def _root_.rime_earned.pieces.ramp.run := @X.pieces_ramp_run

def _root_.rime_earned.pieces.ramp.draw := @X.pieces_ramp_draw

def _root_.rime_earned.pieces.ramp.coin_commitment := @X.pieces_ramp_coin_commitment

def _root_.rime_earned.pieces.ramp.contribution := @X.pieces_ramp_contribution

def _root_.rime_earned.pieces.ramp.keygen_mask := @X.pieces_ramp_keygen_mask

def _root_.rime_earned.pieces.ramp.seal := @X.pieces_ramp_seal

def _root_.rime_earned.capped.ext.identity := @X.capped_ext_identity

def _root_.rime_earned.capped.ext.sign := @X.capped_ext_sign

def _root_.rime_earned.capped.ext.verify := @X.capped_ext_verify

def _root_.rime_earned.capped.ext.kem_public := @X.capped_ext_kem_public

def _root_.rime_earned.capped.ext.kem_valid := @X.capped_ext_kem_valid

def _root_.rime_earned.capped.ext.encaps := @X.capped_ext_encaps

def _root_.rime_earned.capped.ext.decaps := @X.capped_ext_decaps

def _root_.rime_earned.capped.hash.shake256 := @X.capped_hash_shake256

def _root_.rime_earned.capped.hash.labelled := @X.capped_hash_labelled

def _root_.rime_earned.capped.hash.f := @X.capped_hash_f

def _root_.rime_earned.pieces.labels.description := @X.pieces_labels_description

def _root_.rime_earned.pieces.labels.entry := @X.pieces_labels_entry

def _root_.rime_earned.pieces.labels.view := @X.pieces_labels_view

def _root_.rime_earned.pieces.labels.pair := @X.pieces_labels_pair

def _root_.rime_earned.pieces.labels.seed_digest := @X.pieces_labels_seed_digest

def _root_.rime_earned.pieces.labels.salt := @X.pieces_labels_salt

def _root_.rime_earned.pieces.labels.opening := @X.pieces_labels_opening

def _root_.rime_earned.pieces.labels.key_identifier := @X.pieces_labels_key_identifier

end rime_earned
