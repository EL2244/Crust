-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedAhead.Types
import Rust.Std.Extra.Zeroizing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_helped.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- Trait implementation: [zeroize::{impl core::default::Default for zeroize::Zeroizing<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_helped.zeroize.Zeroizing.Insts.CoreDefaultDefault {Z : Type}
  (coredefaultDefaultInst : core.default.Default Z) (ZeroizeInst :
  zeroize.Zeroize Z) : core.default.Default (zeroize.Zeroizing Z) := {
  default := zeroize.Zeroizing.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst ZeroizeInst
}

end glaze_helped
