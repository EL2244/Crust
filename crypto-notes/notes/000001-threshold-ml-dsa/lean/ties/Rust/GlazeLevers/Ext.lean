-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLevers.Types
import Rust.GlazeLevers.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

/-- The calls that leave the translated code. -/
class Ext extends toGlazeSamples : glaze_lasting_samples.Ext where


variable [X : Ext]

end glaze_lasting_levers
