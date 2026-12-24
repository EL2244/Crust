-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FreshetScore.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet_score

/-- The calls that leave the translated code. -/
class Ext extends toQuorumLock : quorum_lock.Ext, toRangeKeys : range_keys.Ext where


variable [X : Ext]

end freshet_score
