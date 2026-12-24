-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

/-- The calls that leave the translated code. -/
class Ext extends toMoulinCore : moulin_core.Ext, toSeedEngine : seed_engine.Ext where


variable [X : Ext]

end frazil
