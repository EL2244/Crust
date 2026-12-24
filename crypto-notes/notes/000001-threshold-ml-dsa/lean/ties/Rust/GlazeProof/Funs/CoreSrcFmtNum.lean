-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeProof.Types
import Rust.GlazeProof.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

variable [X : Ext]

/-- Trait implementation: [core::fmt::num::imp::{impl core::fmt::Display for u64}]
    Source: 'core/src/fmt/num.rs' -/
@[reducible]
def _root_.glaze_proof.U64.Insts.CoreFmtDisplay : core.fmt.Display Std.U64 := {
  fmt := core.fmt.num.imp.DisplayU64.fmt
}

end glaze_proof
