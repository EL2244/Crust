-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

/-- The calls that leave the translated code. -/
class Ext where
  /-- nunatak::hash::stream -/
  hash_stream : Array Std.U8 32#usize → Array Std.U8 64#usize → Slice Std.U8 → Std.U32 → Result mldsa.keccak.Stream
  /-- nunatak::hash::nonce_piece -/
  hash_nonce_piece : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  /-- nunatak::hash::attempt_piece -/
  hash_attempt_piece : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Result ((alloc.vec.Vec Std.I32) × (alloc.vec.Vec Std.I32) × (alloc.vec.Vec Std.U8))
  /-- nunatak::hash::eta -/
  hash_eta : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Result (alloc.vec.Vec Std.U8)
  /-- nunatak::hash::coin_words -/
  hash_coin_words : mldsa.keccak.Stream → Result ((Array Std.U64 4#usize) × mldsa.keccak.Stream)
  /-- nunatak::hash::digest -/
  hash_digest : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- nunatak::hash::coin_head -/
  hash_coin_head : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- nunatak::hash::point_words -/
  hash_point_words : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U64 4#usize)
  /-- nunatak::hash::oracle_words -/
  hash_oracle_words : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.Usize → Result (alloc.vec.Vec (Array Std.U64 4#usize))
  /-- nunatak::hash::weight_words -/
  hash_weight_words : Array Std.U8 32#usize → Std.Usize → Result (alloc.vec.Vec (Array Std.U64 4#usize))
  /-- nunatak::hash::mac -/
  hash_mac : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- nunatak::hash::key_masks -/
  hash_key_masks : Array Std.U8 32#usize → Array Std.U8 64#usize → Result (alloc.vec.Vec (Array Std.U32 9#usize))
  /-- nunatak::hash::chi -/
  hash_chi : Array Std.U8 32#usize → Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U32)
  /-- nunatak::hash::tag_masks -/
  hash_tag_masks : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Result ((Array Std.U32 9#usize) × (Array Std.U32 9#usize))
  /-- nunatak::hash::eta_key -/
  hash_eta_key : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Result ((Array Std.U8 32#usize) × (Array Std.U8 32#usize))
  /-- nunatak::hash::sid -/
  hash_sid : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- nunatak::hash::pad_name -/
  hash_pad_name : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- nunatak::ext::EK_LEN -/
  ext_EK_LEN : Result Std.Usize
  /-- nunatak::ext::CT_LEN -/
  ext_CT_LEN : Result Std.Usize
  /-- nunatak::ext::public_key -/
  ext_public_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- nunatak::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- nunatak::ext::decapsulate -/
  ext_decapsulate : Array Std.U8 64#usize → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))
  /-- nunatak::hash::point_residues -/
  hash_point_residues : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U32 11#usize)
  /-- nunatak::hash::oracle_residues -/
  hash_oracle_residues : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.Usize → Result (alloc.vec.Vec (Array Std.U32 11#usize))
  /-- nunatak::hash::weight_residues -/
  hash_weight_residues : Array Std.U8 32#usize → Std.Usize → Result (alloc.vec.Vec (Array Std.U32 11#usize))
  /-- nunatak::hash::coin_residues -/
  hash_coin_residues : mldsa.keccak.Stream → Result ((Array Std.U32 11#usize) × mldsa.keccak.Stream)
  /-- nunatak::hash::below_q -/
  hash_below_q : mldsa.keccak.Stream → Result (Std.U32 × mldsa.keccak.Stream)
  /-- nunatak::hash::hedge -/
  hash_hedge : Array Std.U8 32#usize → Std.U64 → Array Std.U8 32#usize → Result (Array Std.U8 32#usize)
  /-- nunatak::hash::coins -/
  hash_coins : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- nunatak::hash::online_mac_key -/
  hash_online_mac_key : Array Std.U8 32#usize → Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- nunatak::hash::uniform -/
  hash_uniform : mldsa.keccak.Stream → Slice Std.U32 → Result (mldsa.keccak.Stream × (Slice Std.U32))
  /-- nunatak::hash::below -/
  hash_below : mldsa.keccak.Stream → Std.U32 → Std.U32 → Result (Std.U32 × mldsa.keccak.Stream)

variable [X : Ext]

def _root_.nunatak.hash.stream := @X.hash_stream

def _root_.nunatak.hash.nonce_piece := @X.hash_nonce_piece

def _root_.nunatak.hash.attempt_piece := @X.hash_attempt_piece

def _root_.nunatak.hash.eta := @X.hash_eta

def _root_.nunatak.hash.coin_words := @X.hash_coin_words

def _root_.nunatak.hash.digest := @X.hash_digest

def _root_.nunatak.hash.coin_head := @X.hash_coin_head

def _root_.nunatak.hash.point_words := @X.hash_point_words

def _root_.nunatak.hash.oracle_words := @X.hash_oracle_words

def _root_.nunatak.hash.weight_words := @X.hash_weight_words

def _root_.nunatak.hash.mac := @X.hash_mac

def _root_.nunatak.hash.key_masks := @X.hash_key_masks

def _root_.nunatak.hash.chi := @X.hash_chi

def _root_.nunatak.hash.tag_masks := @X.hash_tag_masks

def _root_.nunatak.hash.eta_key := @X.hash_eta_key

def _root_.nunatak.hash.sid := @X.hash_sid

def _root_.nunatak.hash.pad_name := @X.hash_pad_name

def _root_.nunatak.ext.EK_LEN := @X.ext_EK_LEN

def _root_.nunatak.ext.CT_LEN := @X.ext_CT_LEN

def _root_.nunatak.ext.public_key := @X.ext_public_key

def _root_.nunatak.ext.encapsulate := @X.ext_encapsulate

def _root_.nunatak.ext.decapsulate := @X.ext_decapsulate

def _root_.nunatak.hash.point_residues := @X.hash_point_residues

def _root_.nunatak.hash.oracle_residues := @X.hash_oracle_residues

def _root_.nunatak.hash.weight_residues := @X.hash_weight_residues

def _root_.nunatak.hash.coin_residues := @X.hash_coin_residues

def _root_.nunatak.hash.below_q := @X.hash_below_q

def _root_.nunatak.hash.hedge := @X.hash_hedge

def _root_.nunatak.hash.coins := @X.hash_coins

def _root_.nunatak.hash.online_mac_key := @X.hash_online_mac_key

def _root_.nunatak.hash.uniform := @X.hash_uniform

def _root_.nunatak.hash.below := @X.hash_below

end nunatak
