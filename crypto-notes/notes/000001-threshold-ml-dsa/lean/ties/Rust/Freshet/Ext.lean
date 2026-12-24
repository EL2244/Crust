-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

/-- The calls that leave the translated code. -/
class Ext extends toQuorumLock : quorum_lock.Ext, toRangeKeys : range_keys.Ext where
  /-- freshet::ext::public_key -/
  ext_public_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- freshet::ext::seal -/
  ext_seal : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize)))
  /-- freshet::ext::unseal -/
  ext_unseal : Array Std.U8 64#usize → Slice Std.U8 → Result (Array Std.U8 32#usize)
  /-- freshet::ext::key_fits -/
  ext_key_fits : Slice Std.U8 → Result Bool
  /-- freshet::steer::row_score -/
  steer_row_score : Array Std.U16 256#usize → Slice Std.U16 → Result Std.U32

variable [X : Ext]

def _root_.freshet.ext.public_key := @X.ext_public_key

def _root_.freshet.ext.seal := @X.ext_seal

def _root_.freshet.ext.unseal := @X.ext_unseal

def _root_.freshet.ext.key_fits := @X.ext_key_fits

def _root_.freshet.steer.row_score := @X.steer_row_score

end freshet
