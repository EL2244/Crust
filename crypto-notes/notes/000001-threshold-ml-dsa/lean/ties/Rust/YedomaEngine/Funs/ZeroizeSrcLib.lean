-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaEngine.Types
import Rust.YedomaEngine.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.yedoma.I32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I32 := {
  coremarkerCopyInst := core.marker.CopyI32
  coredefaultDefaultInst := core.default.DefaultI32
}

end yedoma
