-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamples.Types
import Rust.GlazeSamples.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

/-- The calls that leave the translated code. -/
class Ext extends toGlazeLasting : glaze_lasting.Ext where


variable [X : Ext]

end glaze_lasting_samples
