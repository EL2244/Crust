-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

/-- The calls that leave the translated code. -/
class Ext extends moulin_core.Ext where
  /-- moulin_majority::ext::decapsulate -/
  ext_decapsulate : Array Std.U8 64#usize → Array Std.U8 1568#usize → Result (Array Std.U8 32#usize)
  /-- moulin_majority::ext::kem_key -/
  ext_kem_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- moulin_majority::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((Array Std.U8 1568#usize) × (Array Std.U8 32#usize)))

variable [X : Ext]

def _root_.moulin_majority.ext.decapsulate := @X.ext_decapsulate

def _root_.moulin_majority.ext.kem_key := @X.ext_kem_key

def _root_.moulin_majority.ext.encapsulate := @X.ext_encapsulate

end moulin_majority
