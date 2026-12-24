-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygenHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen_hash

/-- The calls that leave the translated code. -/
class Ext where
  [toGraupelReshare : graupel_reshare.Ext]
  [toMoulinUnaided : moulin_unaided.Ext]

attribute [instance_reducible, instance] Ext.toGraupelReshare Ext.toMoulinUnaided

variable [X : Ext]

end graupel_keygen_hash
