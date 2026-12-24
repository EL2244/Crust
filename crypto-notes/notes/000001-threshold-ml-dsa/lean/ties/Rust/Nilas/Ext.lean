-- Written by code/translate.sh from the crate nilas. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nilas.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas

/-- The calls that leave the translated code. -/
class Ext where
  /-- nilas::ext::keygen -/
  ext_keygen : mldsa.params.Set → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8)))
  /-- nilas::ext::sign -/
  ext_sign : mldsa.params.Set → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Array Std.U8 32#usize → Result (Option (alloc.vec.Vec Std.U8))
  /-- nilas::ext::verify -/
  ext_verify : mldsa.params.Set → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- nilas::ext::verify_stock -/
  ext_verify_stock : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- nilas::hash::h -/
  hash_h : Slice Std.U8 → Result (Array Std.U8 256#usize)
  /-- nilas::hash::g_mod_q -/
  hash_g_mod_q : Slice Std.U8 → Slice Std.U8 → Result ((Array Std.U8 64#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  /-- nilas::hash::g -/
  hash_g : Slice Std.U8 → Slice Std.U8 → Std.Usize → Result (alloc.vec.Vec Std.U8)
  /-- nilas::hash::matrix -/
  hash_matrix : Array Std.U8 32#usize → Result mldsa.ring.Matrix

variable [X : Ext]

def _root_.nilas.ext.keygen := @X.ext_keygen

def _root_.nilas.ext.sign := @X.ext_sign

def _root_.nilas.ext.verify := @X.ext_verify

def _root_.nilas.ext.verify_stock := @X.ext_verify_stock

def _root_.nilas.hash.h := @X.hash_h

def _root_.nilas.hash.g_mod_q := @X.hash_g_mod_q

def _root_.nilas.hash.g := @X.hash_g

def _root_.nilas.hash.matrix := @X.hash_matrix

end nilas
