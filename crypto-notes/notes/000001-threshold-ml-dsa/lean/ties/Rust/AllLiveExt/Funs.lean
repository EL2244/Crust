-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.AllLiveExt.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live_ext

/-- [all_live::ext::KEM]
    Source: 'all-live/src/ext.rs' -/
@[global_simps, irreducible] def _root_.all_live_ext.ext.KEM : Std.Usize := 1568#usize

end all_live_ext
