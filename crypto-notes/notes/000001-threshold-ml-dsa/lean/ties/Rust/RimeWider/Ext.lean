-- Written by code/translate.sh from the crate rime-wider. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeWider.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_wider

/-- The calls that leave the translated code. -/
class Ext where
  [toAllLive : all_live.Ext]
  [toRime : rime.Ext]
  /-- rime_wider::hash::session -/
  rime_wider_hash_session : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U64 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::h -/
  labels_h : Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::commit -/
  rime_wider_hash_commit : Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::commit_pad -/
  rime_wider_hash_commit_pad : Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Std.Usize → Std.Usize → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::ext::kem_valid -/
  rime_wider_ext_kem_valid : Slice Std.U8 → Result Bool
  /-- rime_wider::hash::parcel_pad -/
  rime_wider_hash_parcel_pad : Array Std.U8 32#usize → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::hash::deal -/
  rime_wider_hash_deal : Array Std.U8 64#usize → Std.U8 → Std.U64 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::ext::encaps -/
  rime_wider_ext_encaps : Slice Std.U8 → Array Std.U8 32#usize → Result ((alloc.vec.Vec Std.U8) × (wipe.Wiped (Array Std.U8 32#usize)))
  /-- rime_wider::labels::record_tag -/
  labels_record_tag : Array Std.U8 32#usize → Std.U16 → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- rime_wider::labels::enrolments -/
  labels_enrolments : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::row -/
  labels_row : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::group -/
  rime_wider_hash_group : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::head -/
  hash_head : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::matrix -/
  labels_matrix : Array Std.U8 32#usize → Result (mldsa.ring.Matrix × Bool)
  /-- rime_wider::labels::sets -/
  labels_sets : Slice Std.U8 → Std.U16 → Std.U16 → Std.Usize → Result (alloc.vec.Vec Std.U64)
  /-- rime_wider::hash::piece -/
  hash_piece : Slice Std.U8 → Array Std.U8 64#usize → Std.Usize → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- rime_wider::hash::seeds_tag -/
  hash_seeds_tag : Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::parcel_digest -/
  rime_wider_hash_parcel_digest : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::deal_key -/
  hash_deal_key : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Result (wipe.Wiped (Array Std.U8 64#usize))
  /-- rime_wider::ext::kem_public -/
  rime_wider_ext_kem_public : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- rime_wider::ext::decaps -/
  rime_wider_ext_decaps : Array Std.U8 64#usize → Slice Std.U8 → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_wider::ext::identity -/
  rime_wider_ext_identity : Array Std.U8 32#usize → Result (alloc.vec.Vec Std.U8)
  /-- rime_wider::ext::sign -/
  rime_wider_ext_sign : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Array Std.U8 32#usize → Result (Option (alloc.vec.Vec Std.U8))
  /-- rime_wider::ext::verify -/
  rime_wider_ext_verify : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- rime_wider::hash::group_key -/
  hash_group_key : Std.U64 → Slice Std.U8 → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_wider::hash::noise -/
  hash_noise : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U64 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- rime_wider::hash::token -/
  rime_wider_hash_token : Array Std.U8 64#usize → Std.U16 → Array Std.U8 32#usize → Array Std.U8 48#usize → Result (wipe.Wiped (Array Std.U8 64#usize))
  /-- rime_wider::hash::nonce -/
  rime_wider_hash_nonce : Array Std.U8 64#usize → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- rime_wider::hash::seed -/
  rime_wider_hash_seed : Array Std.U8 64#usize → Result (wipe.Wiped (Array Std.U8 48#usize))
  /-- rime_wider::hash::label -/
  rime_wider_hash_label : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::pad -/
  rime_wider_hash_pad : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- rime_wider::hash::coins -/
  rime_wider_hash_coins : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::hash::mask -/
  rime_wider_hash_mask : Slice Std.U8 → Array Std.U8 64#usize → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::hash::own_key -/
  hash_own_key : Std.U16 → Slice Std.U8 → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_wider::hash::sub_seed -/
  hash_sub_seed : Array Std.U8 64#usize → Slice Std.U8 → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_wider::hash::sub_seed64 -/
  hash_sub_seed64 : Array Std.U8 64#usize → Slice Std.U8 → Result (wipe.Wiped (Array Std.U8 64#usize))
  /-- rime_wider::hash::run -/
  hash_run : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 32#usize → Result (wipe.Wiped (Array Std.U8 64#usize))
  /-- rime_wider::hash::draw -/
  hash_draw : Array Std.U8 64#usize → Slice Std.U8 → Std.U64 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::hash::coin_commitment -/
  hash_coin_commitment : Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::contribution -/
  hash_contribution : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::hash::keygen_mask -/
  hash_keygen_mask : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::hash::seal -/
  hash_seal : Array Std.U8 32#usize → Std.Usize → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_wider::labels::description -/
  labels_description : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::opening -/
  labels_opening : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::draw_on -/
  labels_draw_on : Array Std.U8 64#usize → Slice Std.U8 → Array Std.U8 64#usize → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- rime_wider::labels::entry -/
  labels_entry : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U8 → Std.U16 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::view -/
  labels_view : Array Std.U8 64#usize → Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::posterior::of -/
  posterior_of : params.Row → Slice Std.U64 → Slice Std.U64 → Std.U32 → Result (alloc.vec.Vec Std.I64)
  /-- rime_wider::labels::key_identifier -/
  labels_key_identifier : Array Std.U8 64#usize → Array Std.U8 64#usize → Array Std.U8 32#usize → Array Std.U8 64#usize → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::contribution_pad -/
  labels_contribution_pad : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- rime_wider::labels::salt -/
  labels_salt : Array Std.U8 64#usize → Array Std.U8 64#usize → Slice Std.U8 → Result ((Array Std.U8 64#usize) × (Array Std.U8 32#usize))
  /-- rime_wider::labels::seed_digest -/
  labels_seed_digest : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.Usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- rime_wider::labels::pair -/
  labels_pair : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U16 → Std.U16 → Array Std.U8 32#usize → Array Std.U8 32#usize → Result (wipe.Wiped (Array Std.U8 32#usize))

attribute [instance_reducible, instance] Ext.toAllLive Ext.toRime

variable [X : Ext]

def _root_.rime_wider.hash.session := @X.rime_wider_hash_session

def _root_.rime_wider.labels.h := @X.labels_h

def _root_.rime_wider.hash.commit := @X.rime_wider_hash_commit

def _root_.rime_wider.hash.commit_pad := @X.rime_wider_hash_commit_pad

def _root_.rime_wider.ext.kem_valid := @X.rime_wider_ext_kem_valid

def _root_.rime_wider.hash.parcel_pad := @X.rime_wider_hash_parcel_pad

def _root_.rime_wider.hash.deal := @X.rime_wider_hash_deal

def _root_.rime_wider.ext.encaps := @X.rime_wider_ext_encaps

def _root_.rime_wider.labels.record_tag := @X.labels_record_tag

def _root_.rime_wider.labels.enrolments := @X.labels_enrolments

def _root_.rime_wider.labels.row := @X.labels_row

def _root_.rime_wider.hash.group := @X.rime_wider_hash_group

def _root_.rime_wider.hash.head := @X.hash_head

def _root_.rime_wider.labels.matrix := @X.labels_matrix

def _root_.rime_wider.labels.sets := @X.labels_sets

def _root_.rime_wider.hash.piece := @X.hash_piece

def _root_.rime_wider.hash.seeds_tag := @X.hash_seeds_tag

def _root_.rime_wider.hash.parcel_digest := @X.rime_wider_hash_parcel_digest

def _root_.rime_wider.hash.deal_key := @X.hash_deal_key

def _root_.rime_wider.ext.kem_public := @X.rime_wider_ext_kem_public

def _root_.rime_wider.ext.decaps := @X.rime_wider_ext_decaps

def _root_.rime_wider.ext.identity := @X.rime_wider_ext_identity

def _root_.rime_wider.ext.sign := @X.rime_wider_ext_sign

def _root_.rime_wider.ext.verify := @X.rime_wider_ext_verify

def _root_.rime_wider.hash.group_key := @X.hash_group_key

def _root_.rime_wider.hash.noise := @X.hash_noise

def _root_.rime_wider.hash.token := @X.rime_wider_hash_token

def _root_.rime_wider.hash.nonce := @X.rime_wider_hash_nonce

def _root_.rime_wider.hash.seed := @X.rime_wider_hash_seed

def _root_.rime_wider.hash.label := @X.rime_wider_hash_label

def _root_.rime_wider.hash.pad := @X.rime_wider_hash_pad

def _root_.rime_wider.hash.coins := @X.rime_wider_hash_coins

def _root_.rime_wider.hash.mask := @X.rime_wider_hash_mask

def _root_.rime_wider.hash.own_key := @X.hash_own_key

def _root_.rime_wider.hash.sub_seed := @X.hash_sub_seed

def _root_.rime_wider.hash.sub_seed64 := @X.hash_sub_seed64

def _root_.rime_wider.hash.run := @X.hash_run

def _root_.rime_wider.hash.draw := @X.hash_draw

def _root_.rime_wider.hash.coin_commitment := @X.hash_coin_commitment

def _root_.rime_wider.hash.contribution := @X.hash_contribution

def _root_.rime_wider.hash.keygen_mask := @X.hash_keygen_mask

def _root_.rime_wider.hash.seal := @X.hash_seal

def _root_.rime_wider.labels.description := @X.labels_description

def _root_.rime_wider.labels.opening := @X.labels_opening

def _root_.rime_wider.labels.draw_on := @X.labels_draw_on

def _root_.rime_wider.labels.entry := @X.labels_entry

def _root_.rime_wider.labels.view := @X.labels_view

def _root_.rime_wider.posterior.of := @X.posterior_of

def _root_.rime_wider.labels.key_identifier := @X.labels_key_identifier

def _root_.rime_wider.labels.contribution_pad := @X.labels_contribution_pad

def _root_.rime_wider.labels.salt := @X.labels_salt

def _root_.rime_wider.labels.seed_digest := @X.labels_seed_digest

def _root_.rime_wider.labels.pair := @X.labels_pair

end rime_wider
