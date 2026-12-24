-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealtCalls.Types
import Rust.PingoHelpedDealtCalls.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Dealing]

/-- [glaze_helped::dealt::engine::wire::{impl core::ops::drop::Drop for glaze_helped::dealt::engine::wire::Wire}::drop]:
    Source: 'glaze/helped/src/dealt/engine/wire.rs' -/
def _root_.glaze_helped.dealt.engine.wire.Wire.Insts.CoreOpsDropDrop.drop
  (self : dealt.engine.wire.Wire) : Result dealt.engine.wire.Wire := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) self
  ok v

end glaze_helped
