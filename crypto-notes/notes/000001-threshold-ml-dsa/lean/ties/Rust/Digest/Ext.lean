-- Written by code/translate.sh from the crate aggregate-digest. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Digest.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_digest

/-- The calls that leave the translated code. -/
class Ext where
  /-- aggregate_digest::ext::sha512 -/
  ext_sha512 : Slice Std.U8 → Result (Array Std.U8 64#usize)

variable [X : Ext]

def _root_.aggregate_digest.ext.sha512 := @X.ext_sha512

end aggregate_digest
