-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedKeys.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i128}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_joined.I128.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I128 := {
  coremarkerCopyInst := core.marker.CopyI128
  coredefaultDefaultInst := core.default.DefaultI128
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_joined.U32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.glaze_joined.I32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I32 := {
  coremarkerCopyInst := core.marker.CopyI32
  coredefaultDefaultInst := core.default.DefaultI32
}

end glaze_joined
