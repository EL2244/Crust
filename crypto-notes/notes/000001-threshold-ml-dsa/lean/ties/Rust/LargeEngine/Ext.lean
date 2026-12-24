-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngine.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

/-- The calls that leave the translated code. -/
class Ext extends seed_engine.Ext where
  /-- large_engine::ext::public_key -/
  ext_public_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- large_engine::ext::encapsulate -/
  large_engine_ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- large_engine::ext::decapsulate -/
  large_engine_ext_decapsulate : Array Std.U8 64#usize → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))

variable [X : Ext]

def _root_.large_engine.ext.public_key := @X.ext_public_key

def _root_.large_engine.ext.encapsulate := @X.large_engine_ext_encapsulate

def _root_.large_engine.ext.decapsulate := @X.large_engine_ext_decapsulate

end large_engine
