-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversSign.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u16}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.U16.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U16 := {
  coremarkerCopyInst := core.marker.CopyU16
  coredefaultDefaultInst := core.default.DefaultU16
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for usize}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.Usize.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.Usize := {
  coremarkerCopyInst := core.marker.CopyUsize
  coredefaultDefaultInst := core.default.DefaultUsize
}

end glaze_lasting_levers
