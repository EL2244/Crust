-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Pingo.Funs
import Rust.PingoKeys.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::seeds::Pass]
    Source: 'glaze/shared/src/seeds.rs' -/
structure seeds.Pass where
  sizes : alloc.vec.Vec Std.U8
  fields : Std.Usize
  first : Std.Usize
  room : seeds.Room
  sums : seeds.Sums

end pingo
