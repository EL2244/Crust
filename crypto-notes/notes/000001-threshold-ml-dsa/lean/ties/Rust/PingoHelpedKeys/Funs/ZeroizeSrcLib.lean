-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedKeys.Types
import Rust.PingoKeys.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : pingo.Keys]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for (A, B)}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_helped.Pair.Insts.ZeroizeZeroize {A : Type} {B : Type} (ZeroizeInst :
  zeroize.Zeroize A) (ZeroizeInst1 : zeroize.Zeroize B) : zeroize.Zeroize (A ×
  B) := {
  zeroize := Pair.Insts.ZeroizeZeroize.zeroize ZeroizeInst ZeroizeInst1
}

end glaze_helped
