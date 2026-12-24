-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Models.Secret
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::secret::{impl core::ops::deref::Deref<T> for moulin_majority_full::secret::Secret<T>}::deref]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.Secret.Insts.CoreOpsDerefDeref.deref
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result T
  := do
  ok self

/-- Trait implementation: [moulin_majority_full::secret::{impl moulin_majority_full::secret::Wipe for alloc::vec::Vec<T>}]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full.alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe {T : Type}
  (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T) : secret.Wipe
  (alloc.vec.Vec T) := {
  wipe := alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe.wipe
    zeroizeDefaultIsZeroesInst
}

/-- [moulin_majority_full::secret::{impl core::ops::drop::Drop for moulin_majority_full::secret::Secret<T>}::drop]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.Secret.Insts.CoreOpsDropDrop.drop
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result (secret.Secret T)
  := do
  let t ← WipeInst.wipe self
  ok t

/-- [moulin_majority_full::secret::{moulin_majority_full::secret::Secret<alloc::vec::Vec<T>>}::push]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.SecretVec.push
  {T : Type} (zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes T)
  (self : secret.Secret (alloc.vec.Vec T)) (value : T) :
  Result (secret.Secret (alloc.vec.Vec T))
  := do
  let self1 ← secret.SecretVec.room zeroizeDefaultIsZeroesInst self 1#usize
  let v ← alloc.vec.Vec.push self1 value
  ok v

/-- [moulin_majority_full::secret::{moulin_majority_full::secret::Secret<T>}::new]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.Secret.new
  {T : Type} (WipeInst : secret.Wipe T) (value : T) :
  Result (secret.Secret T)
  := do
  ok value

/-- [moulin_majority_full::secret::{impl moulin_majority_full::secret::Wipe for [T; N]}::wipe]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.Array.Insts.Moulin_majority_fullSecretWipe.wipe
  {T : Type} {N : Std.Usize} (zeroizeZeroizeInst : zeroize.Zeroize T)
  (self : Array T N) :
  Result (Array T N)
  := do
  Array.Insts.ZeroizeZeroize.zeroize zeroizeZeroizeInst self

/-- Trait implementation: [moulin_majority_full::secret::{impl moulin_majority_full::secret::Wipe for [T; N]}]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full.Array.Insts.Moulin_majority_fullSecretWipe {T : Type} (N : Std.Usize)
  (zeroizeZeroizeInst : zeroize.Zeroize T) : secret.Wipe (Array T N) := {
  wipe := Array.Insts.Moulin_majority_fullSecretWipe.wipe zeroizeZeroizeInst
}

/-- [moulin_majority_full::secret::{impl core::ops::deref::DerefMut<T> for moulin_majority_full::secret::Secret<T>}::deref_mut]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
  {T : Type} (WipeInst : secret.Wipe T) (self : secret.Secret T) :
  Result (T × (T → secret.Secret T))
  := do
  let back := fun t => t
  ok (self, back)

/-- [moulin_majority_full::secret::{moulin_majority_full::secret::Secret<alloc::vec::Vec<T>>}::extend_from_slice]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.SecretVec.extend_from_slice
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

/-- [moulin_majority_full::secret::{impl core::default::Default for moulin_majority_full::secret::Secret<T>}::default]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.Secret.Insts.CoreDefaultDefault.default
  {T : Type} (coredefaultDefaultInst : core.default.Default T) (WipeInst :
  secret.Wipe T) :
  Result (secret.Secret T)
  := do
  let t ← coredefaultDefaultInst.default
  ok t

/-- Trait implementation: [moulin_majority_full::secret::{impl core::default::Default for moulin_majority_full::secret::Secret<T>}]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full.secret.Secret.Insts.CoreDefaultDefault {T : Type} (coredefaultDefaultInst :
  core.default.Default T) (WipeInst : secret.Wipe T) : core.default.Default
  (secret.Secret T) := {
  default := secret.Secret.Insts.CoreDefaultDefault.default
    coredefaultDefaultInst WipeInst
}

/-- [moulin_majority_full::secret::{impl core::clone::Clone for moulin_majority_full::secret::Secret<T>}::clone]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.Secret.Insts.CoreCloneClone.clone
  {T : Type} (corecloneCloneInst : core.clone.Clone T) (WipeInst : secret.Wipe
  T) (self : secret.Secret T) :
  Result (secret.Secret T)
  := do
  let t ← corecloneCloneInst.clone self
  ok t

/-- [moulin_majority_full::secret::{impl core::convert::From<T> for moulin_majority_full::secret::Secret<T>}::from]:
    Source: 'moulin/majority-full/src/secret.rs' -/
def _root_.moulin_majority_full.secret.Secret.Insts.CoreConvertFrom.from
  {T : Type} (WipeInst : secret.Wipe T) (value : T) :
  Result (secret.Secret T)
  := do
  ok value

/-- Trait implementation: [moulin_majority_full::secret::{impl core::convert::From<T> for moulin_majority_full::secret::Secret<T>}]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full.secret.Secret.Insts.CoreConvertFrom {T : Type} (WipeInst : secret.Wipe T) :
  core.convert.From (secret.Secret T) T := {
  «from» := secret.Secret.Insts.CoreConvertFrom.from WipeInst
}

end moulin_majority_full
