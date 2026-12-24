-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

/-- The calls that leave the translated code. -/
class Ext where
  /-- seed_engine::ext::{seed_engine::ext::Cipher}::new -/
  ext_Cipher_new : Slice Std.U8 → Result ext.Cipher
  /-- seed_engine::ext::{seed_engine::ext::Cipher}::encrypt -/
  ext_Cipher_encrypt : ext.Cipher → Slice (Array Std.U8 16#usize) → Slice (Array Std.U8 16#usize) → Result (Slice (Array Std.U8 16#usize))
  /-- seed_engine::ext::{seed_engine::ext::Cipher}::pour -/
  ext_Cipher_pour {S : Type} (SinkInst : ext.Sink S) : ext.Cipher → Std.U64 → Std.Usize → S → Result S
  /-- seed_engine::ext::to_line -/
  ext_to_line : Slice Std.U64 → Result Std.Usize
  /-- seed_engine::ext::kem_key -/
  ext_kem_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- seed_engine::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- seed_engine::ext::decapsulate -/
  ext_decapsulate : Array Std.U8 64#usize → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))

variable [X : Ext]

def _root_.seed_engine.ext.Cipher.new := @X.ext_Cipher_new

def _root_.seed_engine.ext.Cipher.encrypt := @X.ext_Cipher_encrypt

def _root_.seed_engine.ext.Cipher.pour := @X.ext_Cipher_pour

def _root_.seed_engine.ext.to_line := @X.ext_to_line

def _root_.seed_engine.ext.kem_key := @X.ext_kem_key

def _root_.seed_engine.ext.encapsulate := @X.ext_encapsulate

def _root_.seed_engine.ext.decapsulate := @X.ext_decapsulate

end seed_engine
