-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::relation::{impl core::ops::drop::Drop for glaze_joined::relation::Block}::drop]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.Block.Insts.CoreOpsDropDrop.drop
  (self : relation.Block) : Result relation.Block := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.seed
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.kappa
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.nu
  ok { self with seed := a, kappa := a1, nu := a2 }

/-- [glaze_joined::relation::{impl core::ops::drop::Drop for glaze_joined::relation::Pre}::drop]:
    Source: 'glaze/joined/src/relation.rs' -/
def _root_.glaze_joined.relation.Pre.Insts.CoreOpsDropDrop.drop
  (self : relation.Pre) : Result relation.Pre := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) self.a
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.j
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.e
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.mu
  ok { a, j := a1, e := a2, mu := a3 }

end glaze_joined
