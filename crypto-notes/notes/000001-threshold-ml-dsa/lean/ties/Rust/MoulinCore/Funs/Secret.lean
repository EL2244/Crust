-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Models.Secret
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::secret::{impl core::ops::deref::Deref<T> for moulin_core::secret::Secret<T>}::deref]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result T
  := do
  ok self

/-- [moulin_core::secret::{moulin_core::secret::Secret<T>}::new]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.new
  {T : Type} (WipeInst : secret.Wipe T) (value : T) :
  Result (secret.Secret T)
  := do
  ok value

/-- [moulin_core::secret::{impl core::ops::drop::Drop for moulin_core::secret::Secret<T>}::drop]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.Insts.CoreOpsDropDrop.drop
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result (secret.Secret T)
  := do
  let t ← WipeInst.wipe self
  ok t

/-- Trait implementation: [moulin_core::secret::{impl moulin_core::secret::Wipe for alloc::vec::Vec<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe {T : Type}
  (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) : secret.Wipe
  (alloc.vec.Vec T) := {
  wipe := alloc.vec.Vec.Insts.Moulin_coreSecretWipe.wipe
    zeroizeDefaultIsZeroesInst
}

/-- [moulin_core::secret::{moulin_core::secret::Secret<alloc::vec::Vec<T>>}::push]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.SecretVec.push
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (self : secret.Secret (alloc.vec.Vec T)) (value : T) :
  Result (secret.Secret (alloc.vec.Vec T))
  := do
  let self1 ← secret.SecretVec.room zeroizeDefaultIsZeroesInst self 1#usize
  let v ← alloc.vec.Vec.push self1 value
  ok v

/-- [moulin_core::secret::{impl core::ops::deref::DerefMut<T> for moulin_core::secret::Secret<T>}::deref_mut]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result (T × (T → secret.Secret T))
  := do
  let back := fun t => t
  ok (self, back)

/-- [moulin_core::secret::{impl moulin_core::secret::Wipe for [T; N]}::wipe]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.Array.Insts.Moulin_coreSecretWipe.wipe
  {T : Type} {N : Std.Usize} (zeroizeZeroizeInst : zeroize.Zeroize T)
  (self : Array T N) :
  Result (Array T N)
  := do
  Array.Insts.ZeroizeZeroize.zeroize zeroizeZeroizeInst self

/-- Trait implementation: [moulin_core::secret::{impl moulin_core::secret::Wipe for [T; N]}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.Array.Insts.Moulin_coreSecretWipe {T : Type} (N : Std.Usize)
  (zeroizeZeroizeInst : zeroize.Zeroize T) : secret.Wipe (Array T N) := {
  wipe := Array.Insts.Moulin_coreSecretWipe.wipe zeroizeZeroizeInst
}

/-- [moulin_core::secret::{moulin_core::secret::Secret<alloc::vec::Vec<T>>}::extend_from_slice]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.SecretVec.extend_from_slice
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (self : secret.Secret (alloc.vec.Vec T)) (values : Slice T) :
  Result (secret.Secret (alloc.vec.Vec T))
  := do
  let i := Slice.len values
  let self1 ← secret.SecretVec.room zeroizeDefaultIsZeroesInst self i
  let v ←
    alloc.vec.Vec.extend_from_slice
      zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst self1 values
  ok v

/-- [moulin_core::secret::{impl core::clone::Clone for moulin_core::secret::Secret<T>}::clone]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.Insts.CoreCloneClone.clone
  {T : Type} (corecloneCloneInst : core.clone.Clone T) (WipeInst : secret.Wipe
  T) (self : secret.Secret T) :
  Result (secret.Secret T)
  := do
  let t ← corecloneCloneInst.clone self
  ok t

/-- Trait implementation: [moulin_core::secret::{impl core::clone::Clone for moulin_core::secret::Secret<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret.Insts.CoreCloneClone {T : Type} (corecloneCloneInst :
  core.clone.Clone T) (WipeInst : secret.Wipe T) : core.clone.Clone
  (secret.Secret T) := {
  clone := secret.Secret.Insts.CoreCloneClone.clone corecloneCloneInst WipeInst
}

/-- [moulin_core::secret::{impl core::default::Default for moulin_core::secret::Secret<T>}::default]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
  {T : Type} (coredefaultDefaultInst : core.default.Default T) (WipeInst :
  secret.Wipe T) :
  Result (secret.Secret T)
  := do
  let t ← coredefaultDefaultInst.default
  ok t

/-- Trait implementation: [moulin_core::secret::{impl core::default::Default for moulin_core::secret::Secret<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret.Insts.CoreDefaultDefault {T : Type} (coredefaultDefaultInst :
  core.default.Default T) (WipeInst : secret.Wipe T) : core.default.Default
  (secret.Secret T) := {
  default := secret.Secret.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst WipeInst
}

/-- [moulin_core::secret::{impl core::convert::From<T> for moulin_core::secret::Secret<T>}::from]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.Insts.CoreConvertFrom.from
  {T : Type} (WipeInst : secret.Wipe T) (value : T) :
  Result (secret.Secret T)
  := do
  ok value

/-- Trait implementation: [moulin_core::secret::{impl core::convert::From<T> for moulin_core::secret::Secret<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret.Insts.CoreConvertFrom {T : Type} (WipeInst : secret.Wipe T) :
  core.convert.From (secret.Secret T) T := {
  «from» := secret.Secret.Insts.CoreConvertFrom.from WipeInst
}

/-- Trait implementation: [moulin_core::secret::{impl core::ops::deref::Deref<T> for moulin_core::secret::Secret<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret.Insts.CoreOpsDerefDeref {T : Type} (WipeInst : secret.Wipe T)
  : core.ops.deref.Deref (secret.Secret T) T := {
  deref := secret.Secret.Insts.CoreOpsDerefDeref.deref WipeInst
}

/-- Trait implementation: [moulin_core::secret::{impl core::ops::deref::DerefMut<T> for moulin_core::secret::Secret<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut {T : Type} (WipeInst : secret.Wipe
  T) : core.ops.deref.DerefMut (secret.Secret T) T := {
  derefInst := secret.Secret.Insts.CoreOpsDerefDeref WipeInst
  deref_mut := secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut WipeInst
}

/-- [moulin_core::secret::{impl zeroize::Zeroize for moulin_core::secret::Secret<T>}::zeroize]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.Secret.Insts.ZeroizeZeroize.zeroize
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result (secret.Secret T)
  := do
  let t ← WipeInst.wipe self
  ok t

/-- Trait implementation: [moulin_core::secret::{impl zeroize::Zeroize for moulin_core::secret::Secret<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret.Insts.ZeroizeZeroize {T : Type} (WipeInst : secret.Wipe T) :
  zeroize.Zeroize (secret.Secret T) := {
  zeroize := secret.Secret.Insts.ZeroizeZeroize.zeroize WipeInst
}

/-- Trait implementation: [moulin_core::secret::{impl core::ops::drop::Drop for moulin_core::secret::Secret<T>}]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core.secret.Secret.Insts.CoreOpsDropDrop {T : Type} (WipeInst : secret.Wipe T) :
  core.ops.drop.Drop (secret.Secret T) := {
  drop := secret.Secret.Insts.CoreOpsDropDrop.drop WipeInst
}

/-- [moulin_core::secret::clearing::clear]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.clearing.clear : Result Unit := do
  let a := Array.repeat 262144#usize 0#u8
  let _ ← core.hint.black_box a
  ok ()

/-- [moulin_core::secret::clearing::apart]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.clearing.apart
  {T : Type} {T1 : Type} (coreopsfunctionFnOnceT1TupleTInst :
  core.ops.function.FnOnce T1 Unit T) (f : T1) :
  Result T
  := do
  coreopsfunctionFnOnceT1TupleTInst.call_once f ()

/-- [moulin_core::secret::clearing]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.clearing
  {T : Type} {T1 : Type} (coreopsfunctionFnOnceT1TupleTInst :
  core.ops.function.FnOnce T1 Unit T) (f : T1) :
  Result T
  := do
  secret.clearing.clear
  let out ← secret.clearing.apart coreopsfunctionFnOnceT1TupleTInst f
  secret.clearing.clear
  ok out

/-- [moulin_core::secret::clearing_near::apart]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.clearing_near.apart
  {T0 : Type} (coreopsfunctionFnOnceT0TupleTupleInst : core.ops.function.FnOnce
  T0 Unit Unit) (f : T0) :
  Result Unit
  := do
  coreopsfunctionFnOnceT0TupleTupleInst.call_once f ()

/-- [moulin_core::secret::clearing_near::clear]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.clearing_near.clear : Result Unit := do
  let a := Array.repeat 4096#usize 0#u8
  let _ ← core.hint.black_box a
  ok ()

/-- [moulin_core::secret::clearing_near]:
    Source: 'moulin/core/src/secret.rs' -/
def _root_.moulin_core.secret.clearing_near
  {T0 : Type} (coreopsfunctionFnOnceT0TupleTupleInst : core.ops.function.FnOnce
  T0 Unit Unit) (f : T0) :
  Result Unit
  := do
  secret.clearing_near.apart coreopsfunctionFnOnceT0TupleTupleInst f
  secret.clearing_near.clear

end moulin_core
