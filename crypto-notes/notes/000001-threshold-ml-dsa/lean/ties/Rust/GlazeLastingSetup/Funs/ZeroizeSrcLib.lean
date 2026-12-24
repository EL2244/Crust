-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSetup.Types
import Rust.Std.Extra.Zeroizing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl core::clone::Clone for zeroize::Zeroizing<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_lasting.zeroize.Zeroizing.Insts.CoreCloneClone {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) (corecloneCloneInst : core.clone.Clone Z) :
  core.clone.Clone (zeroize.Zeroizing Z) := {
  clone := zeroize.Zeroizing.Insts.CoreCloneClone.clone ZeroizeInst
    corecloneCloneInst
}

end glaze_lasting
