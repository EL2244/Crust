-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Glaze.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::dealer::Dealing]
    Source: 'glaze/core/src/dealer.rs' -/
@[discriminant isize]
inductive dealer.Dealing where
| Unsupported : dealer.Dealing
| Check : key.KeyCheck → dealer.Dealing

/-- [glaze::dealer::Member]
    Source: 'glaze/core/src/dealer.rs' -/
structure dealer.Member where
  id : Std.Usize
  share : alloc.vec.Vec (Array Std.I64 256#usize)
  rest : alloc.vec.Vec (Array Std.I64 256#usize)
  scale : Std.I64
  pairs : alloc.vec.Vec (Array Std.U8 32#usize)

end glaze
