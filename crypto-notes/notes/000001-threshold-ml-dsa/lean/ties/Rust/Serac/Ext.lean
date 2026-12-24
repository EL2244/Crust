-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

/-- The calls that leave the translated code. -/
class Ext extends toMoulinCore : moulin_core.Ext, toNunatakCores : nunatak_cores.Ext where


variable [X : Ext]

end serac
