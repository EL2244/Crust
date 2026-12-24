-- Written by code/translate.sh from the crate chain-handshake. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Handshake.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_handshake

/-- The calls that leave the translated code. -/
class Ext where
  /-- chain_handshake::ext::p521_base -/
  ext_p521_base : Array Std.U8 98#usize → Result (Array Std.U8 133#usize)
  /-- chain_handshake::ext::mlkem_public -/
  ext_mlkem_public : Array Std.U8 64#usize → Result (Array Std.U8 1568#usize)
  /-- chain_handshake::ext::p521 -/
  ext_p521 : Array Std.U8 98#usize → Array Std.U8 133#usize → Result (Option (Array Std.U8 66#usize))
  /-- chain_handshake::ext::p521_valid -/
  ext_p521_valid : Array Std.U8 133#usize → Result Bool
  /-- chain_handshake::ext::mlkem_encaps -/
  ext_mlkem_encaps : Array Std.U8 1568#usize → Array Std.U8 32#usize → Result (Option ((Array Std.U8 1568#usize) × (Array Std.U8 32#usize)))
  /-- chain_handshake::ext::mlkem_decaps -/
  ext_mlkem_decaps : Array Std.U8 64#usize → Array Std.U8 1568#usize → Result (Array Std.U8 32#usize)
  /-- chain_handshake::ext::equal -/
  ext_equal : Array Std.U8 32#usize → Array Std.U8 32#usize → Result Bool

variable [X : Ext]

def _root_.chain_handshake.ext.p521_base := @X.ext_p521_base

def _root_.chain_handshake.ext.mlkem_public := @X.ext_mlkem_public

def _root_.chain_handshake.ext.p521 := @X.ext_p521

def _root_.chain_handshake.ext.p521_valid := @X.ext_p521_valid

def _root_.chain_handshake.ext.mlkem_encaps := @X.ext_mlkem_encaps

def _root_.chain_handshake.ext.mlkem_decaps := @X.ext_mlkem_decaps

def _root_.chain_handshake.ext.equal := @X.ext_equal

end chain_handshake
