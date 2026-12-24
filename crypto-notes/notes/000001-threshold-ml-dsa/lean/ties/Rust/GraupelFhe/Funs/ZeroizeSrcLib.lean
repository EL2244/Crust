-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelFhe.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_fhe.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_fhe.U32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u128}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_fhe.U128.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U128 := {
  coremarkerCopyInst := core.marker.CopyU128
  coredefaultDefaultInst := core.default.DefaultU128
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.graupel_fhe.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

end graupel_fhe
