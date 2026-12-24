-- Written by code/translate.sh from the crate quorum-lock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.QuorumLock.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace quorum_lock

/-- The calls that leave the translated code. -/
class Ext where
  /-- quorum_lock::hash::coefficients -/
  hash_coefficients : Array Std.U8 32#usize → Array Std.U8 32#usize → Std.Usize → Result (alloc.vec.Vec (Array Std.U32 9#usize))
  /-- quorum_lock::hash::digest -/
  hash_digest : Array Std.U8 32#usize → Slice Std.U8 → Result (Array Std.U8 48#usize)
  /-- quorum_lock::hash::multipliers -/
  hash_multipliers : Array Std.U8 48#usize → Result (Array (Array Std.U32 9#usize) 5#usize)
  /-- quorum_lock::hash::salt -/
  hash_salt : Array Std.U8 32#usize → Std.U8 → Array Std.U8 48#usize → Slice Std.U8 → Result (Array Std.U8 16#usize)
  /-- quorum_lock::hash::tag -/
  hash_tag : Array Std.U8 48#usize → Array Std.U8 16#usize → Std.U8 → Std.U8 → Array Std.U32 9#usize → Std.Usize → Result (alloc.vec.Vec Std.U8)
  /-- quorum_lock::hash::check -/
  hash_check : Array Std.U8 48#usize → Array Std.U8 16#usize → Std.U8 → Array Std.U32 9#usize → Result (Array Std.U8 24#usize)
  /-- quorum_lock::hash::pad -/
  hash_pad : Array Std.U8 48#usize → Array Std.U8 16#usize → Std.U8 → Array Std.U32 9#usize → Std.Usize → Result (alloc.vec.Vec Std.U8)

variable [X : Ext]

def _root_.quorum_lock.hash.coefficients := @X.hash_coefficients

def _root_.quorum_lock.hash.digest := @X.hash_digest

def _root_.quorum_lock.hash.multipliers := @X.hash_multipliers

def _root_.quorum_lock.hash.salt := @X.hash_salt

def _root_.quorum_lock.hash.tag := @X.hash_tag

def _root_.quorum_lock.hash.check := @X.hash_check

def _root_.quorum_lock.hash.pad := @X.hash_pad

end quorum_lock
