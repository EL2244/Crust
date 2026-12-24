-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::pins::pin::Which]
    Source: 'aggregate/verify/src/pins/pin.rs' -/
@[discriminant isize]
inductive pins.pin.Which where
| Middle : pins.pin.Which
| Outer : pins.pin.Which

/-- [aggregate_verify::pins::pin::Pin]
    Source: 'aggregate/verify/src/pins/pin.rs' -/
structure pins.pin.Pin where
  version : Std.U8
  lc : Std.U8
  ln : Std.U8
  system : pins.pin.Which
  label : Std.U64
  key : Array Std.U64 7#usize
  nv : Std.U32
  max_words : Std.U32
  files : Std.Usize
  value : Array Std.U64 4#usize

end aggregate_verify
