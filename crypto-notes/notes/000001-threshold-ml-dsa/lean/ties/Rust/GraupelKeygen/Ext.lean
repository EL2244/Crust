-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

/-- The calls that leave the translated code. -/
class Ext where
  [toGraupelReshare : graupel_reshare.Ext]
  [toMoulinUnaided : moulin_unaided.Ext]
  /-- graupel_keygen::ext::rows_in_order -/
  ext_rows_in_order : Result (alloc.vec.Vec graupel_fhe.table.Row)
  /-- graupel_keygen::hash::half -/
  hash_half : Slice Std.U8 → Slice Std.U8 → Std.Usize → Std.U64 → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  /-- graupel_keygen::ext::label -/
  ext_label : graupel_fhe.table.RowKind → Result (alloc.vec.Vec Std.U8)
  /-- graupel_keygen::ext::adjoint -/
  ext_adjoint : Result graupel_fhe.adjoint.Adjoint
  /-- graupel_keygen::hash::claim_weights -/
  hash_claim_weights : Array Std.U8 64#usize → Slice moulin_core.field.Fp → Std.Usize → Std.Usize → Std.U64 → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  /-- graupel_keygen::ext::pull_back -/
  ext_pull_back : graupel_fhe.adjoint.Adjoint → Std.U64 → Slice Std.U64 → Slice graupel_fhe.table.Row → Slice (Array Std.Usize 2#usize) → Slice (Option (Array (alloc.vec.Vec Std.U32) 2#usize)) → Slice Std.U64 → Result graupel_fhe.adjoint.Weights
  /-- graupel_keygen::ext::valid_key -/
  graupel_keygen_ext_valid_key : Slice Std.U8 → Result Bool
  /-- graupel_keygen::hash::pair_key_half -/
  hash_pair_key_half : Slice Std.U8 → Std.Usize → Std.Usize → Array Std.U8 64#usize → Slice Std.U8 → Slice Std.U8 → Result (zeroize.Zeroizing (Array Std.U8 32#usize))
  /-- graupel_keygen::ext::decapsulate -/
  graupel_keygen_ext_decapsulate : Array Std.U8 64#usize → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))
  /-- graupel_keygen::ext::encapsulate -/
  graupel_keygen_ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- graupel_keygen::ext::dealer -/
  ext_dealer : Slice Std.I64 → Slice Std.I64 → Slice Std.I64 → Slice Std.I64 → Slice Std.I64 → Result graupel_fhe.dealer.Dealer
  /-- graupel_keygen::ext::main_row -/
  ext_main_row : graupel_fhe.dealer.Dealer → graupel_fhe.table.Row → Slice Std.U32 → Slice Std.I64 → Result (alloc.vec.Vec Std.U32)
  /-- graupel_keygen::ext::lock_row -/
  ext_lock_row : graupel_fhe.table.Row → Slice Std.I64 → Slice Std.I64 → Slice Std.I64 → Slice Std.U32 → Result (alloc.vec.Vec Std.U32)
  /-- graupel_keygen::ext::trial -/
  ext_trial : Slice Std.U8 → Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) graupel.Abort)
  /-- graupel_keygen::ext::table_hash -/
  ext_table_hash : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- graupel_keygen::hash::projection_row -/
  hash_projection_row : Array Std.U8 64#usize → Slice moulin_core.field.Fp → Std.Usize → Std.Usize → Result (alloc.vec.Vec Std.U8)
  /-- graupel_keygen::hash::form_weights -/
  hash_form_weights : Array Std.U8 64#usize → Slice moulin_core.field.Fp → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  /-- graupel_keygen::hash::point -/
  hash_point : Slice Std.U8 → Slice Std.U8 → Array Std.U8 64#usize → Std.Usize → Std.Usize → Array Std.U8 64#usize → Std.Usize → Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))

attribute [instance_reducible, instance] Ext.toGraupelReshare Ext.toMoulinUnaided

variable [X : Ext]

def _root_.graupel_keygen.ext.rows_in_order := @X.ext_rows_in_order

def _root_.graupel_keygen.hash.half := @X.hash_half

def _root_.graupel_keygen.ext.label := @X.ext_label

def _root_.graupel_keygen.ext.adjoint := @X.ext_adjoint

def _root_.graupel_keygen.hash.claim_weights := @X.hash_claim_weights

def _root_.graupel_keygen.ext.pull_back := @X.ext_pull_back

def _root_.graupel_keygen.ext.valid_key := @X.graupel_keygen_ext_valid_key

def _root_.graupel_keygen.hash.pair_key_half := @X.hash_pair_key_half

def _root_.graupel_keygen.ext.decapsulate := @X.graupel_keygen_ext_decapsulate

def _root_.graupel_keygen.ext.encapsulate := @X.graupel_keygen_ext_encapsulate

def _root_.graupel_keygen.ext.dealer := @X.ext_dealer

def _root_.graupel_keygen.ext.main_row := @X.ext_main_row

def _root_.graupel_keygen.ext.lock_row := @X.ext_lock_row

def _root_.graupel_keygen.ext.trial := @X.ext_trial

def _root_.graupel_keygen.ext.table_hash := @X.ext_table_hash

def _root_.graupel_keygen.hash.projection_row := @X.hash_projection_row

def _root_.graupel_keygen.hash.form_weights := @X.hash_form_weights

def _root_.graupel_keygen.hash.point := @X.hash_point

end graupel_keygen
