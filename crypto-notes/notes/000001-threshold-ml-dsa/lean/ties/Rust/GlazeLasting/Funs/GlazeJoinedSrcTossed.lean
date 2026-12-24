-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLasting.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLasting.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_joined::tossed::OPENING]
    Source: 'glaze/joined/src/tossed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.glaze_joined.tossed.OPENING : Result Std.Usize :=
  glaze_joined.tossed.SECRET + glaze_joined.tossed.SHORT

end glaze_lasting
