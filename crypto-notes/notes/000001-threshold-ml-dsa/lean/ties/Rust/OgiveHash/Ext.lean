-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OgiveHash.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive_hash

/-- The calls that leave the translated code. -/
class Ext where
  [toAllLive : all_live.Ext]
  [toNunatak : nunatak.Ext]
  [toRime : rime.Ext]

attribute [instance_reducible, instance] Ext.toAllLive Ext.toNunatak Ext.toRime

variable [X : Ext]

end ogive_hash
