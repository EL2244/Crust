-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeys.Types
import Rust.RangeKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

/-- The calls that leave the translated code. -/
class Ext extends nilas.Ext where
  /-- range_keys::ext::open -/
  ext_open : Bool → Result Bool
  /-- range_keys::ext::valid_key -/
  ext_valid_key : Slice Std.U8 → Result Bool
  /-- range_keys::ext::kem_key -/
  ext_kem_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- range_keys::hash::g_values -/
  hash_g_values : Slice Std.U8 → Slice Std.U8 → Std.Usize → Std.Usize → Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))
  /-- range_keys::ext::decapsulate -/
  ext_decapsulate : Array Std.U8 64#usize → Array Std.U8 1568#usize → Result (Array Std.U8 32#usize)
  /-- range_keys::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize)))

variable [X : Ext]

def _root_.range_keys.ext.open := @X.ext_open

def _root_.range_keys.ext.valid_key := @X.ext_valid_key

def _root_.range_keys.ext.kem_key := @X.ext_kem_key

def _root_.range_keys.hash.g_values := @X.hash_g_values

def _root_.range_keys.ext.decapsulate := @X.ext_decapsulate

def _root_.range_keys.ext.encapsulate := @X.ext_encapsulate

end range_keys
