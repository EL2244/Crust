-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedHash.Types
import Rust.Gauss.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned_hash

/-- The calls that leave the translated code. -/
class Ext extends gauss.Ext where
  /-- rime::ext::identity -/
  rime_ext_identity : Array Std.U8 32#usize → Result (alloc.vec.Vec Std.U8)
  /-- rime::ext::sign -/
  rime_ext_sign : Array Std.U8 32#usize → Slice Std.U8 → Slice Std.U8 → Array Std.U8 32#usize → Result (Option (alloc.vec.Vec Std.U8))
  /-- rime::ext::verify -/
  rime_ext_verify : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Result Bool
  /-- rime::hash::shake256 -/
  rime_hash_shake256 : Slice Std.U8 → Slice Std.U8 → Result (Slice Std.U8)
  /-- rime::hash::f -/
  rime_hash_f : Array Std.U8 32#usize → Std.U8 → Std.U32 → Std.Usize → Array Std.U8 64#usize → Result (rime.wipe.Wiped (alloc.vec.Vec (Array Std.U8 136#usize)))

variable [X : Ext]

def _root_.rime_earned_hash.rime.ext.identity := @X.rime_ext_identity

def _root_.rime_earned_hash.rime.ext.sign := @X.rime_ext_sign

def _root_.rime_earned_hash.rime.ext.verify := @X.rime_ext_verify

def _root_.rime_earned_hash.rime.hash.shake256 := @X.rime_hash_shake256

def _root_.rime_earned_hash.rime.hash.f := @X.rime_hash_f

end rime_earned_hash
