-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedPool.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::tossed::SHORT]
    Source: 'glaze/joined/src/tossed.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.tossed.SHORT : Std.Usize := form.TOSSED_BLOCK.digest

/-- [glaze_joined::tossed::SECRET]
    Source: 'glaze/joined/src/tossed.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.tossed.SECRET : Std.Usize := 32#usize

end glaze_joined
