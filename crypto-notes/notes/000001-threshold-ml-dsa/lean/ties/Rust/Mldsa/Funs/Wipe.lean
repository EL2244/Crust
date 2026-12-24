-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Types
import Rust.Mldsa.Funs.Keccak
import Rust.Mldsa.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::encode::SecretParts}::drop]:
    Source: 'common/mldsa/src/wipe.rs' -/
def _root_.mldsa.encode.SecretParts.Insts.CoreOpsDropDrop.drop
  (self : encode.SecretParts) : Result encode.SecretParts := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.key
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.s1
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.s2
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.t0
  ok { self with key := a, s1 := a1, s2 := a2, t0 := a3 }

/-- [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::keccak::Xof}::drop]:
    Source: 'common/mldsa/src/wipe.rs' -/
def _root_.mldsa.keccak.Xof.Insts.CoreOpsDropDrop.drop
  (self : keccak.Xof) : Result keccak.Xof := do
  keccak.Xof.clear self

/-- [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::keccak::Stream}::drop]:
    Source: 'common/mldsa/src/wipe.rs' -/
def _root_.mldsa.keccak.Stream.Insts.CoreOpsDropDrop.drop
  (self : keccak.Stream) : Result keccak.Stream := do
  keccak.Stream.clear self

/-- [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::wipe::StackWipe<N>}::drop]:
    Source: 'common/mldsa/src/wipe.rs' -/
def _root_.mldsa.wipe.StackWipe.Insts.CoreOpsDropDrop.drop
  {N : Std.Usize} (self : wipe.StackWipe N) : Result (wipe.StackWipe N) := do
  let a := Array.repeat N 0#u8
  let _ ← core.hint.black_box a
  ok self

/-- Trait implementation: [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::wipe::StackWipe<N>}]
    Source: 'common/mldsa/src/wipe.rs' -/
@[reducible]
def _root_.mldsa.wipe.StackWipe.Insts.CoreOpsDropDrop (N : Std.Usize) : core.ops.drop.Drop
  (wipe.StackWipe N) := {
  drop := wipe.StackWipe.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::keccak::Xof}]
    Source: 'common/mldsa/src/wipe.rs' -/
@[reducible]
def _root_.mldsa.keccak.Xof.Insts.CoreOpsDropDrop : core.ops.drop.Drop keccak.Xof := {
  drop := keccak.Xof.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::keccak::Stream}]
    Source: 'common/mldsa/src/wipe.rs' -/
@[reducible]
def _root_.mldsa.keccak.Stream.Insts.CoreOpsDropDrop : core.ops.drop.Drop keccak.Stream := {
  drop := keccak.Stream.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [mldsa::wipe::{impl core::ops::drop::Drop for mldsa::encode::SecretParts}]
    Source: 'common/mldsa/src/wipe.rs' -/
@[reducible]
def _root_.mldsa.encode.SecretParts.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  encode.SecretParts := {
  drop := encode.SecretParts.Insts.CoreOpsDropDrop.drop
}

end mldsa
