-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.I32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I32 := {
  coremarkerCopyInst := core.marker.CopyI32
  coredefaultDefaultInst := core.default.DefaultI32
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.U64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U64 := {
  coremarkerCopyInst := core.marker.CopyU64
  coredefaultDefaultInst := core.default.DefaultU64
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for i64}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.I64.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.I64 := {
  coremarkerCopyInst := core.marker.CopyI64
  coredefaultDefaultInst := core.default.DefaultI64
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u32}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.U32.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U32 := {
  coremarkerCopyInst := core.marker.CopyU32
  coredefaultDefaultInst := core.default.DefaultU32
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.rime.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

end rime
