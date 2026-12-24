-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

/-- The calls that leave the translated code. -/
class Ext extends toMoulinMPC : moulin_core.Ext where
  /-- moulin_unaided::ext::kem_public -/
  ext_kem_public : Slice Std.U8 → Result (alloc.vec.Vec Std.U8)
  /-- moulin_unaided::ext::encapsulate -/
  ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))))
  /-- moulin_unaided::ext::decapsulate -/
  ext_decapsulate : Slice Std.U8 → Slice Std.U8 → Result (Option (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))

variable [X : Ext]

def _root_.moulin_unaided.ext.kem_public := @X.ext_kem_public

def _root_.moulin_unaided.ext.encapsulate := @X.ext_encapsulate

def _root_.moulin_unaided.ext.decapsulate := @X.ext_decapsulate

end moulin_unaided
