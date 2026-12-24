-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [core::convert::num::{impl core::convert::From<u32> for i64}]
    Source: 'core/src/convert/num.rs' -/
@[reducible]
def _root_.moulin_majority_full.I64.Insts.CoreConvertFromU32 : core.convert.From Std.I64 Std.U32 := {
  «from» := I64.Insts.CoreConvertFromU32.from
}

end moulin_majority_full
