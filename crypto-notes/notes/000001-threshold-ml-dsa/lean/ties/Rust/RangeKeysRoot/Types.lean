-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.RangeKeys.Funs
import Rust.NilasRoot.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

variable [X : range_keys.Ext]

/-- [range_keys::root::Approver]
    Source: 'range-keys/src/root.rs' -/
structure root.Approver where
  group : shape.Group
  policy : nilas_root.Policy

end range_keys
