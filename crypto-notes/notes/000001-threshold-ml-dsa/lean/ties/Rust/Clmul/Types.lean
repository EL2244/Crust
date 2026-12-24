-- Written by code/translate.sh from the crate clmul. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace clmul

/-- Trait declaration: [clmul::Element]
    Source: 'common/clmul/src/lib.rs' -/
structure Element (Self : Type) where
  coreconvertAsRefSelfArrayU644Inst : core.convert.AsRef Self (Array Std.U64
    4#usize)
  coreconvertAsMutSelfArrayU644Inst : core.convert.AsMut Self (Array Std.U64
    4#usize)

/-- [clmul::Plain]
    Source: 'common/clmul/src/lib.rs' -/
@[reducible]
def Plain := Array Std.U64 4#usize

end clmul
