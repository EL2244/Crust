-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesRelation.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i16}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.I16.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I16 := {
  coremarkerCopyInst := core.marker.CopyI16
  coredefaultDefaultInst := core.default.DefaultI16
}

end glaze_lasting_samples
