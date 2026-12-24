-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Gauss.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

/-- The calls that leave the translated code. -/
class Ext extends toGauss : gauss.Ext, toGlazeProof : glaze_proof.Ext where


variable [X : Ext]

end glaze
