-- Written by code/translate.sh from the crate glaze-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeEngine.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_engine

/-- The calls that leave the translated code. -/
class Ext extends toGlaze : glaze.Ext, toMoulinUnaided : moulin_unaided.Ext where


variable [X : Ext]

end glaze_engine
