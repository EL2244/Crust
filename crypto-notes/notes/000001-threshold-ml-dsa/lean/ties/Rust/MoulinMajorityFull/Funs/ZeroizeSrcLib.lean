-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoreSrcDefault
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i128}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full.I128.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I128 := {
  coremarkerCopyInst := core.marker.CopyI128
  coredefaultDefaultInst := core.default.DefaultI128
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full.I64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I64 := {
  coremarkerCopyInst := core.marker.CopyI64
  coredefaultDefaultInst := core.default.DefaultI64
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for bool}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_majority_full.Bool.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Bool := {
  coremarkerCopyInst := core.core.marker.CopyBool
  coredefaultDefaultInst := Bool.Insts.CoreDefaultDefault
}

end moulin_majority_full
