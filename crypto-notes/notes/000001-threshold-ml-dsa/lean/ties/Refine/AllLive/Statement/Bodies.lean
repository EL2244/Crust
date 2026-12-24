import Refine.AllLive.Statement.Outside
import Refine.Mldsa.Statement.Samplers
import Rust.AllLiveHash.Funs
/-! # What hash.rs computes

The file hash.rs is translated a second time (Rust.AllLiveHash), down to the Keccak permutation of the crate mldsa. Its
bodies meet the laws of Computes at cSHAKE256 under the labels, SHAKE256, and ExpandA and ExpandS at the bounds on their
loops, which keep what they read if their bytes run out. So the calls of ML-KEM-1024 alone are not translated.

These functions are fixed, and they are not independent: ExpandS and H read one SHAKE256, and ML-KEM calls SHAKE256 and
SHAKE128 too. The bounds on forgery are means over independent random tables, and do not read these bodies. No theorem
covers the step from the standards' functions to such tables. -/
noncomputable section
namespace AllLive.Tie
open Classical Common

/-- The ASCII bytes of a string. -/
def ascii (s : String) : Bytes := s.toList.map fun c => .ofNat 256 c.toNat
/-- The functions of the standards. The customization string of cSHAKE256 is "all-live/" followed by the label. -/
def standard : Oracles where
  h label input := Fips204.Keccak.cshake256 (ascii ("all-live/" ++ label)) input
  fips y i := Fips204.Keccak.shake256 y i.val
  mat rho := Fips204.toMat (Refine.Mldsa.matrixOf Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn rho))
  key seed := let v := Refine.Mldsa.vectorsOf Fips204.ml65 Fips204.real Refine.Mldsa.used (List.ofFn seed)
    (fun j => .ofNat 9 (Fips204.toVec v.1 j + 4).toNat, fun j => .ofNat 9 (Fips204.toVec v.2 j + 4).toNat)
/-- The instance with the translated bodies of hash.rs in place of its fields. -/
abbrev bodies (X : all_live.Ext) : all_live.Ext :=
  have : all_live_hash.Ext := { X.toExt with }
  { X with
    hash_h := all_live_hash.hash.h, hash_matrix := all_live_hash.hash.matrix, hash_secret := all_live_hash.hash.secret,
    hash_dealing := all_live_hash.hash.dealing, hash_deal := all_live_hash.hash.deal, hash_parcel_pad := all_live_hash.hash.parcel_pad,
    hash_parcel_tag := all_live_hash.hash.parcel_tag, hash_parcel_digest := all_live_hash.hash.parcel_digest,
    hash_group := all_live_hash.hash.group, hash_token := all_live_hash.hash.token, hash_nonce := all_live_hash.hash.nonce,
    hash_seed := all_live_hash.hash.seed, hash_commit := all_live_hash.hash.commit,
    hash_commit_pad := all_live_hash.hash.commit_pad, hash_session := all_live_hash.hash.session,
    hash_label := all_live_hash.hash.label, hash_pad := all_live_hash.hash.pad, hash_coins := all_live_hash.hash.coins,
    hash_mask := all_live_hash.hash.mask }
/-- If X meets the laws at some functions, then X with the translated bodies meets them at the standards' functions. -/
def Bodies : Prop := ∀ (X : all_live.Ext) (φ : Fns) (O : Oracles), Computes (X := X) φ O → Computes (X := bodies X) φ standard
end AllLive.Tie
