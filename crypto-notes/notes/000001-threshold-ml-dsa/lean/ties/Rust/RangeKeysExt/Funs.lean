-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RangeKeysExt.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys_ext

/-- [range_keys::ext::open]:
    Source: 'range-keys/src/ext.rs' -/
def _root_.range_keys_ext.ext.open (test : Bool) : Result Bool := do
  ct.open core.core.marker.CopyBool test

end range_keys_ext
