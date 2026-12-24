-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.GlazeProof.Funs
import Rust.Glaze.Funs
import Rust.MoulinUnaided.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined_tossed

/-- [glaze_joined::form::Params]
    Source: 'glaze/joined/src/form.rs' -/
structure form.Params where
  digest : Std.Usize
  width : Std.Usize
  rows : Std.Usize
  layers : Std.Usize
  points : Std.Usize
  combinations : Std.Usize
  log_leaves : Std.U32
  positions : Std.Usize
  tests : Std.Usize
  work : Array Std.U32 2#usize

end glaze_joined_tossed
