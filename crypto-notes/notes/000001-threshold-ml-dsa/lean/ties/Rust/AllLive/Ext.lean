-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLive.Types
import Rust.Gauss.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

/-- The calls that leave the translated code. -/
class Ext extends gauss.Ext where
  /-- all_live::hash::h -/
  hash_h : Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 256#usize)
  /-- all_live::hash::commit -/
  hash_commit : Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- all_live::hash::commit_pad -/
  hash_commit_pad : Array Std.U8 64#usize → Std.U16 → Slice Std.U8 → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- all_live::ext::kem_public -/
  ext_kem_public : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- all_live::hash::secret -/
  hash_secret : Array Std.U8 64#usize → Slice (Array Std.U32 256#usize) → Slice (Array Std.U32 256#usize) → Result ((Slice (Array Std.U32 256#usize)) × (Slice (Array Std.U32 256#usize)))
  /-- all_live::hash::deal -/
  hash_deal : Array Std.U8 64#usize → Std.U8 → Std.U16 → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- all_live::hash::parcel_tag -/
  hash_parcel_tag : Array Std.U8 32#usize → Std.U16 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- all_live::hash::parcel_pad -/
  hash_parcel_pad : Array Std.U8 32#usize → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- all_live::ext::encaps -/
  ext_encaps : Slice Std.U8 → Array Std.U8 32#usize → Result ((alloc.vec.Vec Std.U8) × (wipe.Wiped (Array Std.U8 32#usize)))
  /-- all_live::ext::kem_valid -/
  ext_kem_valid : Slice Std.U8 → Result Bool
  /-- all_live::hash::matrix -/
  hash_matrix : Array Std.U8 32#usize → Result mldsa.ring.Matrix
  /-- all_live::hash::dealing -/
  hash_dealing : Array Std.U8 64#usize → Array Std.U8 3#usize → Slice (alloc.vec.Vec Std.U8) → Result (wipe.Wiped (Array Std.U8 64#usize))
  /-- all_live::hash::parcel_digest -/
  hash_parcel_digest : Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- all_live::ext::KEM -/
  ext_KEM : Result Std.Usize
  /-- all_live::ext::decaps -/
  ext_decaps : Array Std.U8 64#usize → Slice Std.U8 → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- all_live::hash::group -/
  hash_group : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- all_live::hash::token -/
  hash_token : Array Std.U8 64#usize → Std.U16 → Array Std.U8 32#usize → Array Std.U8 48#usize → Result (wipe.Wiped (Array Std.U8 64#usize))
  /-- all_live::hash::nonce -/
  hash_nonce : Array Std.U8 64#usize → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- all_live::hash::seed -/
  hash_seed : Array Std.U8 64#usize → Result (wipe.Wiped (Array Std.U8 48#usize))
  /-- all_live::hash::session -/
  hash_session : Array Std.U8 64#usize → Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- all_live::hash::label -/
  hash_label : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- all_live::hash::pad -/
  hash_pad : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- all_live::hash::coins -/
  hash_coins : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))
  /-- all_live::hash::mask -/
  hash_mask : Slice Std.U8 → Array Std.U8 64#usize → Std.U16 → Std.Usize → Result (wipe.Wiped (alloc.vec.Vec Std.U8))

variable [X : Ext]

def _root_.all_live.hash.h := @X.hash_h

def _root_.all_live.hash.commit := @X.hash_commit

def _root_.all_live.hash.commit_pad := @X.hash_commit_pad

def _root_.all_live.ext.kem_public := @X.ext_kem_public

def _root_.all_live.hash.secret := @X.hash_secret

def _root_.all_live.hash.deal := @X.hash_deal

def _root_.all_live.hash.parcel_tag := @X.hash_parcel_tag

def _root_.all_live.hash.parcel_pad := @X.hash_parcel_pad

def _root_.all_live.ext.encaps := @X.ext_encaps

def _root_.all_live.ext.kem_valid := @X.ext_kem_valid

def _root_.all_live.hash.matrix := @X.hash_matrix

def _root_.all_live.hash.dealing := @X.hash_dealing

def _root_.all_live.hash.parcel_digest := @X.hash_parcel_digest

def _root_.all_live.ext.KEM := @X.ext_KEM

def _root_.all_live.ext.decaps := @X.ext_decaps

def _root_.all_live.hash.group := @X.hash_group

def _root_.all_live.hash.token := @X.hash_token

def _root_.all_live.hash.nonce := @X.hash_nonce

def _root_.all_live.hash.seed := @X.hash_seed

def _root_.all_live.hash.session := @X.hash_session

def _root_.all_live.hash.label := @X.hash_label

def _root_.all_live.hash.pad := @X.hash_pad

def _root_.all_live.hash.coins := @X.hash_coins

def _root_.all_live.hash.mask := @X.hash_mask

end all_live
