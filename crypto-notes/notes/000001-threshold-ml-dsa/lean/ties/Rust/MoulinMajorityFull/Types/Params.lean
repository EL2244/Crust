-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::params::Params]
    Source: 'moulin/majority-full/src/params.rs' -/
structure params.Params where
  id : Std.U32
  scales : Array Std.I64 2#usize
  lifts : Array Std.U64 2#usize
  widths : Array Std.U64 2#usize
  caps : Array Std.U64 2#usize
  window : Array Std.U64 2#usize
  margin : Std.I32

end moulin_majority_full
