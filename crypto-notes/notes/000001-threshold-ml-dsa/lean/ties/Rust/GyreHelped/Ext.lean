-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelped.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

/-- The calls that leave the translated code. -/
class Ext where
  /-- gyre_helped::hash::digest -/
  hash_digest : Slice Std.U8 → Slice (Slice Std.U8) → Result (Array Std.U8 64#usize)
  /-- gyre_helped::hash::values -/
  hash_values : Slice Std.U8 → Slice (Slice Std.U8) → Std.Usize → Result (alloc.vec.Vec Std.U32)
  /-- gyre_helped::hash::short -/
  hash_short : Slice Std.U8 → Slice (Slice Std.U8) → Result (Array Std.U8 32#usize)

variable [X : Ext]

def _root_.gyre_helped.hash.digest := @X.hash_digest

def _root_.gyre_helped.hash.values := @X.hash_values

def _root_.gyre_helped.hash.short := @X.hash_short

end gyre_helped
