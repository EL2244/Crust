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

/-- [glaze_helped::dealt::deal::{impl core::ops::drop::Drop for glaze_helped::dealt::deal::Made}::drop]:
    Source: 'glaze/helped/src/dealt/deal.rs' -/
def _root_.glaze_helped.dealt.deal.Made.Insts.CoreOpsDropDrop.drop
  (self : dealt.deal.Made) : Result dealt.deal.Made := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.listing
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes) self.zero
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      dealt.fp.Fp.Insts.ZeroizeDefaultIsZeroes) self.own
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.own_small
  ok { self with listing := v, zero := v1, own := v2, own_small := v3 }

end glaze_helped
