-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingPool.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_proof::pack::fp_bytes]:
    Source: 'glaze/proof/src/pack.rs' -/
def _root_.glaze_lasting.glaze_proof.pack.fp_bytes (n : Std.Usize) : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize glaze_proof.field.BITS)
  let i1 ← n * i
  core.num.Usize.div_ceil i1 8#usize

end glaze_lasting
