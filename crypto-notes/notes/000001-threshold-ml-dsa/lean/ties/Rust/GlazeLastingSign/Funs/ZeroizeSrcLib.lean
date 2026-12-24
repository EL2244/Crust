-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSign.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for usize}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_lasting.Usize.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.Usize := {
  coremarkerCopyInst := core.marker.CopyUsize
  coredefaultDefaultInst := core.default.DefaultUsize
}

end glaze_lasting
