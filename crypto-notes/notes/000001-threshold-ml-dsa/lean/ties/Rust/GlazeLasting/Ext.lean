-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLasting.Types
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

/-- The calls that leave the translated code. -/
class Ext extends toGlazeJoined : glaze_joined.Ext where
  /-- glaze_lasting::ext::{glaze_lasting::ext::Load}::fresh -/
  ext_Load_fresh : Result ext.Load

variable [X : Ext]

def _root_.glaze_lasting.ext.Load.fresh := @X.ext_Load_fresh

end glaze_lasting
