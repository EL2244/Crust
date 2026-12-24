-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::pool::{ogive::pool::Pool}::name]:
    Source: 'ogive/src/pool.rs' -/
def _root_.ogive.pool.Pool.name (self : pool.Pool) : Result (Array Std.U8 16#usize) := do
  let out := Array.repeat 16#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.pid
      { «end» := 16#usize }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

/-- [ogive::pool::{impl zeroize::Zeroize for ogive::pool::Kit}::zeroize]:
    Source: 'ogive/src/pool.rs' -/
def _root_.ogive.pool.Kit.Insts.ZeroizeZeroize.zeroize
  (self : pool.Kit) : Result pool.Kit := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.mask
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U128.Insts.ZeroizeDefaultIsZeroes) self.bits
  ok { mask := a, bits := a1 }

/-- Trait implementation: [ogive::pool::{impl zeroize::Zeroize for ogive::pool::Kit}]
    Source: 'ogive/src/pool.rs' -/
@[reducible]
def _root_.ogive.pool.Kit.Insts.ZeroizeZeroize : zeroize.Zeroize pool.Kit := {
  zeroize := pool.Kit.Insts.ZeroizeZeroize.zeroize
}

/-- [ogive::pool::{impl core::default::Default for ogive::pool::Kit}::default]:
    Source: 'ogive/src/pool.rs' -/
def _root_.ogive.pool.Kit.Insts.CoreDefaultDefault.default : Result pool.Kit := do
  let a ← core.default.DefaultArray.default 2#usize core.default.DefaultU8
  let a1 ← core.default.DefaultArray.default 2#usize core.default.DefaultU128
  ok { mask := a, bits := a1 }

/-- Trait implementation: [ogive::pool::{impl core::default::Default for ogive::pool::Kit}]
    Source: 'ogive/src/pool.rs' -/
@[reducible]
def _root_.ogive.pool.Kit.Insts.CoreDefaultDefault : core.default.Default pool.Kit := {
  default := pool.Kit.Insts.CoreDefaultDefault.default
}

end ogive
