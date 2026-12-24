-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Gauss.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

/-- The calls that leave the translated code. -/
class Ext extends gauss.Ext where
  /-- rime::hash::shake256 -/
  hash_shake256 : Slice Std.U8 → Slice Std.U8 → Result (Slice Std.U8)
  /-- rime::hash::f -/
  hash_f : Array Std.U8 32#usize → Std.U8 → Std.U32 → Std.Usize → Array Std.U8 64#usize → Result (wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))
  /-- rime::ext::sign -/
  ext_sign : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Array Std.U8 32#usize → Result (Option (alloc.vec.Vec Std.U8))
  /-- rime::ext::verify -/
  ext_verify : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- rime::ext::verify_stock -/
  ext_verify_stock : mldsa.params.Set → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- rime::shaped::math::key_check -/
  shaped_math_key_check : params.Row → arith.Pair → Result Bool
  /-- rime::ext::identity -/
  ext_identity : Array Std.U8 32#usize → Result (alloc.vec.Vec Std.U8)
  /-- rime::hash::shake128 -/
  hash_shake128 : Slice Std.U8 → Slice Std.U8 → Result (Slice Std.U8)
  /-- rime::ext::kem_public -/
  ext_kem_public : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- rime::ext::kem_valid -/
  ext_kem_valid : Slice Std.U8 → Result Bool
  /-- rime::ext::encaps -/
  ext_encaps : Slice Std.U8 → Array Std.U8 32#usize → Result ((alloc.vec.Vec Std.U8) × (wipe.Wiped (Array Std.U8 32#usize)))
  /-- rime::ext::decaps -/
  ext_decaps : Array Std.U8 64#usize → Slice Std.U8 → Result (wipe.Wiped (Array Std.U8 32#usize))
  /-- rime::shaped::math::short_table -/
  shaped_math_short_table : params.Row → Result (Array Std.U128 256#usize)
  /-- rime::shaped::constants -/
  shaped_constants : session.Signer → Std.U16 → Result shaped.Constants

variable [X : Ext]

def _root_.rime.hash.shake256 := @X.hash_shake256

def _root_.rime.hash.f := @X.hash_f

def _root_.rime.ext.sign := @X.ext_sign

def _root_.rime.ext.verify := @X.ext_verify

def _root_.rime.ext.verify_stock := @X.ext_verify_stock

def _root_.rime.shaped.math.key_check := @X.shaped_math_key_check

def _root_.rime.ext.identity := @X.ext_identity

def _root_.rime.hash.shake128 := @X.hash_shake128

def _root_.rime.ext.kem_public := @X.ext_kem_public

def _root_.rime.ext.kem_valid := @X.ext_kem_valid

def _root_.rime.ext.encaps := @X.ext_encaps

def _root_.rime.ext.decaps := @X.ext_decaps

def _root_.rime.shaped.math.short_table := @X.shaped_math_short_table

def _root_.rime.shaped.constants := @X.shaped_constants

end rime
