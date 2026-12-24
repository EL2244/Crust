-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingRelation.Types
import Rust.GlazeLastingRelation.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_lasting.I64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I64 := {
  coremarkerCopyInst := core.marker.CopyI64
  coredefaultDefaultInst := core.default.DefaultI64
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i16}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_lasting.I16.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I16 := {
  coremarkerCopyInst := core.marker.CopyI16
  coredefaultDefaultInst := core.default.DefaultI16
}

end glaze_lasting
