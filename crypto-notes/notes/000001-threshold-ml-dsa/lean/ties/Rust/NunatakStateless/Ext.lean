-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStateless.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

/-- The calls that leave the translated code. -/
class Ext extends nunatak.Ext where
  /-- nunatak_stateless::oracle::prf -/
  oracle_prf : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Result mldsa.keccak.Stream
  /-- nunatak_stateless::oracle::view -/
  oracle_view : Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- nunatak_stateless::oracle::coin_point -/
  oracle_coin_point : Array Std.U8 64#usize → Result (Array Std.U8 32#usize)
  /-- nunatak_stateless::oracle::derive -/
  oracle_derive : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- nunatak_stateless::oracle::view_at -/
  oracle_view_at : Std.U32 → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- nunatak_stateless::oracle::RULES -/
  oracle_RULES : Result Std.U32
  /-- nunatak_stateless::oracle::lasting -/
  oracle_lasting : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec (Array Std.U32 9#usize)))
  /-- nunatak_stateless::oracle::mac -/
  oracle_mac : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- nunatak_stateless::oracle::nonce_piece -/
  oracle_nonce_piece : Array Std.U8 32#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U32 → Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U8))
  /-- nunatak_stateless::oracle::attempt_piece -/
  oracle_attempt_piece : Array Std.U8 32#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Std.U32 → Std.U32 → Result ((alloc.vec.Vec Std.I32) × (alloc.vec.Vec Std.I32) × (alloc.vec.Vec Std.U8))
  /-- nunatak_stateless::oracle::item_mask -/
  oracle_item_mask : Array Std.U8 32#usize → Array Std.U8 64#usize → Array Std.U8 64#usize → Slice Std.U8 → Std.U32 → Std.U32 → Result (Array Std.U32 9#usize)

variable [X : Ext]

def _root_.nunatak_stateless.oracle.prf := @X.oracle_prf

def _root_.nunatak_stateless.oracle.view := @X.oracle_view

def _root_.nunatak_stateless.oracle.coin_point := @X.oracle_coin_point

def _root_.nunatak_stateless.oracle.derive := @X.oracle_derive

def _root_.nunatak_stateless.oracle.view_at := @X.oracle_view_at

def _root_.nunatak_stateless.oracle.RULES := @X.oracle_RULES

def _root_.nunatak_stateless.oracle.lasting := @X.oracle_lasting

def _root_.nunatak_stateless.oracle.mac := @X.oracle_mac

def _root_.nunatak_stateless.oracle.nonce_piece := @X.oracle_nonce_piece

def _root_.nunatak_stateless.oracle.attempt_piece := @X.oracle_attempt_piece

def _root_.nunatak_stateless.oracle.item_mask := @X.oracle_item_mask

end nunatak_stateless
