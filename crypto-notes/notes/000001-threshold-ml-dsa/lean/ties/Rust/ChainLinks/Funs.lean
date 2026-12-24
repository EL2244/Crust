-- Written by code/translate.sh from the crate chain-links. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLinks.Types
import Rust.ChainLinks.Ext
import Rust.ChainLinks.Models.Once
import Rust.Std.Extra.OptionAsDeref
import Rust.Std.Extra.SliceCmp
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_links

variable [X : Ext]

/-- Trait implementation: [alloc::alloc::{impl core::alloc::AllocatorClone for alloc::alloc::Global}]
    Source: 'alloc/src/alloc.rs' -/
@[reducible]
def _root_.chain_links.alloc.alloc.Global.Insts.CoreAllocAllocatorClone :
  core.alloc.AllocatorClone Global := {
  cloneCloneInst := core.core.clone.CloneGlobal
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_links.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- Trait implementation: [zeroize::{impl zeroize::DefaultIsZeroes for u8}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_links.U8.Insts.ZeroizeDefaultIsZeroes : zeroize.DefaultIsZeroes Std.U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coredefaultDefaultInst := core.default.DefaultU8
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for [Z; N]}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_links.Array.Insts.ZeroizeZeroize {Z : Type} (N : Std.Usize) (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Array Z N) := {
  zeroize := Array.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.chain_links.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

/-- [chain_links::frames::HEDGE]
    Source: 'links/src/frames.rs' -/
@[global_simps, irreducible]
def _root_.chain_links.frames.HEDGE : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      112#u8, 113#u8, 45#u8, 108#u8, 105#u8, 110#u8, 107#u8, 115#u8, 47#u8,
      104#u8, 101#u8, 100#u8, 103#u8, 101#u8
      ])

/-- [chain_links::frames::hedge]:
    Source: 'links/src/frames.rs' -/
def _root_.chain_links.frames.hedge
  {I : Type} (chain_handshakestepsIdentityInst : chain_handshake.steps.Identity
  I) (me : I) :
  Result (Array Std.U8 32#usize)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let signature ← chain_handshakestepsIdentityInst.sign me frames.HEDGE s
  let s1 := alloc.vec.Vec.deref signature
  let hedge ← chain_handshake.hash.hedge s1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) signature
  ok hedge

/-- [chain_links::frames::opening]:
    Source: 'links/src/frames.rs' -/
def _root_.chain_links.frames.opening
  {I : Type} (chain_handshakestepsIdentityInst : chain_handshake.steps.Identity
  I) (me : I) (syn : alloc.vec.Vec Std.U8) :
  Result (Array (alloc.vec.Vec Std.U8) 2#usize)
  := do
  let v ← chain_handshakestepsIdentityInst.«name» me
  ok (Array.make 2#usize [ v, syn ])

/-- [chain_links::frames::bound]:
    Source: 'links/src/frames.rs' -/
def _root_.chain_links.frames.bound
  (len : Std.Usize) :
  Result (core.result.Result Std.U32 chain_handshake.steps.Refusal)
  := do
  let r ← core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from len
  match r with
  | core.result.Result.Ok len1 => ok (core.result.Result.Ok len1)
  | core.result.Result.Err _ =>
    ok (core.result.Result.Err chain_handshake.steps.Refusal.Length)

/-- [chain_links::frames::bounds]:
    Source: 'links/src/frames.rs' -/
def _root_.chain_links.frames.bounds
  («name» : Std.Usize) (signature : Std.Usize) :
  Result (core.result.Result frames.Bounds chain_handshake.steps.Refusal)
  := do
  let r ← frames.bound «name»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← chain_handshake.steps.SYN
    let r1 ← frames.bound i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 ← chain_handshake.steps.syn_ack_len signature
      let r2 ← frames.bound i1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let i2 ← chain_handshake.steps.ack_len signature
        let r3 ← frames.bound i2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          ok (core.result.Result.Ok
            { hello := val, syn := val1, syn_ack := val2, ack := val3 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            frames.Bounds (core.convert.FromSame chain_handshake.steps.Refusal)
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          frames.Bounds (core.convert.FromSame chain_handshake.steps.Refusal)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        frames.Bounds (core.convert.FromSame chain_handshake.steps.Refusal)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      frames.Bounds (core.convert.FromSame chain_handshake.steps.Refusal)
      residual

/-- [chain_links::identity::NAME]
    Source: 'links/src/identity.rs' -/
@[global_simps, irreducible] def _root_.chain_links.identity.NAME : Std.Usize := 48#usize

/-- [chain_links::identity::SEED]
    Source: 'links/src/identity.rs' -/
@[global_simps, irreducible] def _root_.chain_links.identity.SEED : Std.Usize := 32#usize

/-- [chain_links::identity::Level::KEY]
    Source: 'links/src/identity.rs' -/
@[global_simps, irreducible, trait_default]
def _root_.chain_links.identity.Level.KEY.default {Self : Type} (LevelInst : identity.Level Self)
  : Result Std.Usize := do
  let s ← LevelInst.SET
  mldsa.params.Set.pk_len s

/-- [chain_links::identity::Level::SIGNATURE]
    Source: 'links/src/identity.rs' -/
@[global_simps, irreducible, trait_default]
def _root_.chain_links.identity.Level.SIGNATURE.default {Self : Type} (LevelInst : identity.Level
  Self) : Result Std.Usize := do
  let s ← LevelInst.SET
  mldsa.params.Set.sig_len s

/-- [chain_links::identity::{impl chain_links::identity::Level for chain_links::identity::MlDsa44}::SET]
    Source: 'links/src/identity.rs' -/
@[global_simps, irreducible]
def _root_.chain_links.identity.MlDsa44.Insts.Chain_linksIdentityLevel.SET : mldsa.params.Set :=
  mldsa.params.Set.MlDsa44

/-- Trait implementation: [chain_links::identity::{impl chain_links::identity::Level for chain_links::identity::MlDsa44}]
    Source: 'links/src/identity.rs' -/
@[reducible]
impl_def identity.MlDsa44.Insts.Chain_linksIdentityLevel : identity.Level
  identity.MlDsa44 := {
  SET := ok identity.MlDsa44.Insts.Chain_linksIdentityLevel.SET
  KEY := identity.Level.KEY.default
    identity.MlDsa44.Insts.Chain_linksIdentityLevel
  SIGNATURE := identity.Level.SIGNATURE.default
    identity.MlDsa44.Insts.Chain_linksIdentityLevel
}

/-- [chain_links::identity::{impl chain_links::identity::Level for chain_links::identity::MlDsa65}::SET]
    Source: 'links/src/identity.rs' -/
@[global_simps, irreducible]
def _root_.chain_links.identity.MlDsa65.Insts.Chain_linksIdentityLevel.SET : mldsa.params.Set :=
  mldsa.params.Set.MlDsa65

/-- Trait implementation: [chain_links::identity::{impl chain_links::identity::Level for chain_links::identity::MlDsa65}]
    Source: 'links/src/identity.rs' -/
@[reducible]
impl_def identity.MlDsa65.Insts.Chain_linksIdentityLevel : identity.Level
  identity.MlDsa65 := {
  SET := ok identity.MlDsa65.Insts.Chain_linksIdentityLevel.SET
  KEY := identity.Level.KEY.default
    identity.MlDsa65.Insts.Chain_linksIdentityLevel
  SIGNATURE := identity.Level.SIGNATURE.default
    identity.MlDsa65.Insts.Chain_linksIdentityLevel
}

/-- [chain_links::identity::{impl chain_links::identity::Level for chain_links::identity::MlDsa87}::SET]
    Source: 'links/src/identity.rs' -/
@[global_simps, irreducible]
def _root_.chain_links.identity.MlDsa87.Insts.Chain_linksIdentityLevel.SET : mldsa.params.Set :=
  mldsa.params.Set.MlDsa87

/-- Trait implementation: [chain_links::identity::{impl chain_links::identity::Level for chain_links::identity::MlDsa87}]
    Source: 'links/src/identity.rs' -/
@[reducible]
impl_def identity.MlDsa87.Insts.Chain_linksIdentityLevel : identity.Level
  identity.MlDsa87 := {
  SET := ok identity.MlDsa87.Insts.Chain_linksIdentityLevel.SET
  KEY := identity.Level.KEY.default
    identity.MlDsa87.Insts.Chain_linksIdentityLevel
  SIGNATURE := identity.Level.SIGNATURE.default
    identity.MlDsa87.Insts.Chain_linksIdentityLevel
}

/-- [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::PublicKey<L>}::deref]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L) :
  Result (Slice Std.U8)
  := do
  let (a, _) := self
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  ok (alloc.vec.Vec.deref p.bytes)

/-- Trait implementation: [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::PublicKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8 {L : Type} (LevelInst :
  identity.Level L) : core.ops.deref.Deref (identity.PublicKey L) (Slice
  Std.U8) := {
  deref := identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst
}

/-- [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::Signature<L>}::deref]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Signature.Insts.CoreOpsDerefDerefSliceU8.deref
  {L : Type} (LevelInst : identity.Level L) (self : identity.Signature L) :
  Result (Slice Std.U8)
  := do
  let (a, _) := self
  let z ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  ok (alloc.vec.Vec.deref v)

/-- Trait implementation: [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::Signature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Signature.Insts.CoreOpsDerefDerefSliceU8 {L : Type} (LevelInst :
  identity.Level L) : core.ops.deref.Deref (identity.Signature L) (Slice
  Std.U8) := {
  deref := identity.Signature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst
}

/-- [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::Name<L>}::deref]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.Insts.CoreOpsDerefDerefSliceU8.deref
  {L : Type} (LevelInst : identity.Level L) (self : identity.Name L) :
  Result (Slice Std.U8)
  := do
  let (a, _) := self
  ok (Array.to_slice a)

/-- Trait implementation: [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::Name<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Name.Insts.CoreOpsDerefDerefSliceU8 {L : Type} (LevelInst :
  identity.Level L) : core.ops.deref.Deref (identity.Name L) (Slice Std.U8)
  := {
  deref := identity.Name.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst
}

/-- [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::NamedSignature<L>}::deref]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedSignature L)
  :
  Result (Slice Std.U8)
  := do
  let (a, _) := self
  let z ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  ok (alloc.vec.Vec.deref v)

/-- Trait implementation: [chain_links::identity::{impl core::ops::deref::Deref<[u8]> for chain_links::identity::NamedSignature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8 {L : Type}
  (LevelInst : identity.Level L) : core.ops.deref.Deref
  (identity.NamedSignature L) (Slice Std.U8) := {
  deref := identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref
    LevelInst
}

/-- [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::PublicKey<L>> for chain_links::identity::PublicKey<L>}::eq]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L)
  (other : identity.PublicKey L) :
  Result Bool
  := do
  let s ←
    identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ←
    identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst other
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::PublicKey<L>> for chain_links::identity::PublicKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.Insts.CoreCmpPartialEqPublicKey {L : Type} (LevelInst :
  identity.Level L) : core.cmp.PartialEq (identity.PublicKey L)
  (identity.PublicKey L) := {
  eq := identity.PublicKey.Insts.CoreCmpPartialEqPublicKey.eq LevelInst
}

/-- [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::Signature<L>> for chain_links::identity::Signature<L>}::eq]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Signature.Insts.CoreCmpPartialEqSignature.eq
  {L : Type} (LevelInst : identity.Level L) (self : identity.Signature L)
  (other : identity.Signature L) :
  Result Bool
  := do
  let s ←
    identity.Signature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ←
    identity.Signature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst other
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::Signature<L>> for chain_links::identity::Signature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Signature.Insts.CoreCmpPartialEqSignature {L : Type} (LevelInst :
  identity.Level L) : core.cmp.PartialEq (identity.Signature L)
  (identity.Signature L) := {
  eq := identity.Signature.Insts.CoreCmpPartialEqSignature.eq LevelInst
}

/-- [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::Name<L>> for chain_links::identity::Name<L>}::eq]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.Insts.CoreCmpPartialEqName.eq
  {L : Type} (LevelInst : identity.Level L) (self : identity.Name L)
  (other : identity.Name L) :
  Result Bool
  := do
  let s ← identity.Name.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ← identity.Name.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst other
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::Name<L>> for chain_links::identity::Name<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Name.Insts.CoreCmpPartialEqName {L : Type} (LevelInst :
  identity.Level L) : core.cmp.PartialEq (identity.Name L) (identity.Name L)
  := {
  eq := identity.Name.Insts.CoreCmpPartialEqName.eq LevelInst
}

/-- [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::NamedSignature<L>> for chain_links::identity::NamedSignature<L>}::eq]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature.Insts.CoreCmpPartialEqNamedSignature.eq
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedSignature L)
  (other : identity.NamedSignature L) :
  Result Bool
  := do
  let s ←
    identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ←
    identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst
      other
  core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialEq<chain_links::identity::NamedSignature<L>> for chain_links::identity::NamedSignature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedSignature.Insts.CoreCmpPartialEqNamedSignature {L : Type}
  (LevelInst : identity.Level L) : core.cmp.PartialEq (identity.NamedSignature
  L) (identity.NamedSignature L) := {
  eq := identity.NamedSignature.Insts.CoreCmpPartialEqNamedSignature.eq
    LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Eq for chain_links::identity::PublicKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.Insts.CoreCmpEq {L : Type} (LevelInst : identity.Level
  L) : core.cmp.Eq (identity.PublicKey L) := {
  partialEqInst := identity.PublicKey.Insts.CoreCmpPartialEqPublicKey LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Eq for chain_links::identity::Signature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Signature.Insts.CoreCmpEq {L : Type} (LevelInst : identity.Level
  L) : core.cmp.Eq (identity.Signature L) := {
  partialEqInst := identity.Signature.Insts.CoreCmpPartialEqSignature LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Eq for chain_links::identity::Name<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Name.Insts.CoreCmpEq {L : Type} (LevelInst : identity.Level L) :
  core.cmp.Eq (identity.Name L) := {
  partialEqInst := identity.Name.Insts.CoreCmpPartialEqName LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Eq for chain_links::identity::NamedSignature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedSignature.Insts.CoreCmpEq {L : Type} (LevelInst :
  identity.Level L) : core.cmp.Eq (identity.NamedSignature L) := {
  partialEqInst := identity.NamedSignature.Insts.CoreCmpPartialEqNamedSignature
    LevelInst
}

/-- [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::PublicKey<L>}::cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.Insts.CoreCmpOrd.cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L)
  (other : identity.PublicKey L) :
  Result Ordering
  := do
  let s ←
    identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ←
    identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst other
  Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 s s1

/-- [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::PublicKey<L>> for chain_links::identity::PublicKey<L>}::partial_cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.Insts.CoreCmpPartialOrdPublicKey.partial_cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L)
  (other : identity.PublicKey L) :
  Result (Option Ordering)
  := do
  let o ← identity.PublicKey.Insts.CoreCmpOrd.cmp LevelInst self other
  ok (some o)

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::PublicKey<L>> for chain_links::identity::PublicKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.Insts.CoreCmpPartialOrdPublicKey {L : Type} (LevelInst :
  identity.Level L) : core.cmp.PartialOrd (identity.PublicKey L)
  (identity.PublicKey L) := {
  partialEqInst := identity.PublicKey.Insts.CoreCmpPartialEqPublicKey LevelInst
  partial_cmp :=
    identity.PublicKey.Insts.CoreCmpPartialOrdPublicKey.partial_cmp LevelInst
}

/-- [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::Signature<L>}::cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Signature.Insts.CoreCmpOrd.cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.Signature L)
  (other : identity.Signature L) :
  Result Ordering
  := do
  let s ←
    identity.Signature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ←
    identity.Signature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst other
  Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 s s1

/-- [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::Signature<L>> for chain_links::identity::Signature<L>}::partial_cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Signature.Insts.CoreCmpPartialOrdSignature.partial_cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.Signature L)
  (other : identity.Signature L) :
  Result (Option Ordering)
  := do
  let o ← identity.Signature.Insts.CoreCmpOrd.cmp LevelInst self other
  ok (some o)

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::Signature<L>> for chain_links::identity::Signature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Signature.Insts.CoreCmpPartialOrdSignature {L : Type} (LevelInst :
  identity.Level L) : core.cmp.PartialOrd (identity.Signature L)
  (identity.Signature L) := {
  partialEqInst := identity.Signature.Insts.CoreCmpPartialEqSignature LevelInst
  partial_cmp :=
    identity.Signature.Insts.CoreCmpPartialOrdSignature.partial_cmp LevelInst
}

/-- [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::Name<L>}::cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.Insts.CoreCmpOrd.cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.Name L)
  (other : identity.Name L) :
  Result Ordering
  := do
  let s ← identity.Name.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ← identity.Name.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst other
  Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 s s1

/-- [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::Name<L>> for chain_links::identity::Name<L>}::partial_cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.Insts.CoreCmpPartialOrdName.partial_cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.Name L)
  (other : identity.Name L) :
  Result (Option Ordering)
  := do
  let o ← identity.Name.Insts.CoreCmpOrd.cmp LevelInst self other
  ok (some o)

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::Name<L>> for chain_links::identity::Name<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Name.Insts.CoreCmpPartialOrdName {L : Type} (LevelInst :
  identity.Level L) : core.cmp.PartialOrd (identity.Name L) (identity.Name L)
  := {
  partialEqInst := identity.Name.Insts.CoreCmpPartialEqName LevelInst
  partial_cmp := identity.Name.Insts.CoreCmpPartialOrdName.partial_cmp
    LevelInst
}

/-- [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::NamedSignature<L>}::cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature.Insts.CoreCmpOrd.cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedSignature L)
  (other : identity.NamedSignature L) :
  Result Ordering
  := do
  let s ←
    identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ←
    identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst
      other
  Slice.Insts.CoreCmpOrd.cmp core.cmp.OrdU8 s s1

/-- [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::NamedSignature<L>> for chain_links::identity::NamedSignature<L>}::partial_cmp]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature.Insts.CoreCmpPartialOrdNamedSignature.partial_cmp
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedSignature L)
  (other : identity.NamedSignature L) :
  Result (Option Ordering)
  := do
  let o ← identity.NamedSignature.Insts.CoreCmpOrd.cmp LevelInst self other
  ok (some o)

/-- Trait implementation: [chain_links::identity::{impl core::cmp::PartialOrd<chain_links::identity::NamedSignature<L>> for chain_links::identity::NamedSignature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedSignature.Insts.CoreCmpPartialOrdNamedSignature {L : Type}
  (LevelInst : identity.Level L) : core.cmp.PartialOrd (identity.NamedSignature
  L) (identity.NamedSignature L) := {
  partialEqInst := identity.NamedSignature.Insts.CoreCmpPartialEqNamedSignature
    LevelInst
  partial_cmp :=
    identity.NamedSignature.Insts.CoreCmpPartialOrdNamedSignature.partial_cmp
    LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::PublicKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.Insts.CoreCmpOrd {L : Type} (LevelInst : identity.Level
  L) : core.cmp.Ord (identity.PublicKey L) := {
  eqInst := identity.PublicKey.Insts.CoreCmpEq LevelInst
  partialOrdInst := identity.PublicKey.Insts.CoreCmpPartialOrdPublicKey
    LevelInst
  cmp := identity.PublicKey.Insts.CoreCmpOrd.cmp LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::Signature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Signature.Insts.CoreCmpOrd {L : Type} (LevelInst : identity.Level
  L) : core.cmp.Ord (identity.Signature L) := {
  eqInst := identity.Signature.Insts.CoreCmpEq LevelInst
  partialOrdInst := identity.Signature.Insts.CoreCmpPartialOrdSignature
    LevelInst
  cmp := identity.Signature.Insts.CoreCmpOrd.cmp LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::Name<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Name.Insts.CoreCmpOrd {L : Type} (LevelInst : identity.Level L) :
  core.cmp.Ord (identity.Name L) := {
  eqInst := identity.Name.Insts.CoreCmpEq LevelInst
  partialOrdInst := identity.Name.Insts.CoreCmpPartialOrdName LevelInst
  cmp := identity.Name.Insts.CoreCmpOrd.cmp LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::cmp::Ord for chain_links::identity::NamedSignature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedSignature.Insts.CoreCmpOrd {L : Type} (LevelInst :
  identity.Level L) : core.cmp.Ord (identity.NamedSignature L) := {
  eqInst := identity.NamedSignature.Insts.CoreCmpEq LevelInst
  partialOrdInst :=
    identity.NamedSignature.Insts.CoreCmpPartialOrdNamedSignature LevelInst
  cmp := identity.NamedSignature.Insts.CoreCmpOrd.cmp LevelInst
}

/-- [chain_links::identity::all_pass]: loop body 0:
    Source: 'links/src/identity.rs' -/
@[rust_loop_body]
def _root_.chain_links.identity.all_pass_loop.body
  (verdicts : Slice Bool) (iter : core.ops.range.Range Std.Usize) (pass : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some i => let b ← Slice.index_usize verdicts i
              ok (cont (iter1, pass && b))

/-- [chain_links::identity::all_pass]: loop 0:
    Source: 'links/src/identity.rs' -/
@[rust_loop]
def _root_.chain_links.identity.all_pass_loop
  (iter : core.ops.range.Range Std.Usize) (verdicts : Slice Bool) (pass : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, pass1) => identity.all_pass_loop.body verdicts iter1 pass1)
    (iter, pass)

/-- [chain_links::identity::all_pass]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.all_pass (verdicts : Slice Bool) : Result Bool := do
  let b ← core.slice.Slice.is_empty verdicts
  let i := Slice.len verdicts
  identity.all_pass_loop { start := 0#usize, «end» := i } verdicts (¬ b)

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::new]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.new
  {L : Type} (LevelInst : identity.Level L) (bytes1 : alloc.vec.Vec Std.U8) :
  Result (identity.PublicKey L)
  := do
  let expanded ←
    std.sync.once_lock.OnceLock.new (Option mldsa.verify.PublicKey)
  let a ← alloc.sync.Arc.new ({ bytes := bytes1, expanded } : identity.Public)
  ok (a, ())

/-- [chain_links::identity::{chain_links::identity::Name<L>}::new]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.new
  {L : Type} (LevelInst : identity.Level L) (bytes1 : Array Std.U8 48#usize) :
  Result (identity.Name L)
  := do
  ok (bytes1, ())

/-- [chain_links::identity::{chain_links::identity::Name<L>}::of]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.of
  {L : Type} (LevelInst : identity.Level L) (key : Slice Std.U8) :
  Result (identity.Name L)
  := do
  let a ← chain_handshake.hash.name key
  identity.Name.new LevelInst a

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::name]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.name
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L) :
  Result (identity.Name L)
  := do
  let s ←
    identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  identity.Name.of LevelInst s

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded::{impl core::ops::function::Fn<(), core::option::Option<alloc::boxed::Box<mldsa::verify::PublicKey>>> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::expanded::{closure}<'_0, L>}::call]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnTupleOptionBoxPublicKey.call
  {L : Type} (LevelInst : identity.Level L)
  (c : identity.PublicKey.expanded.closure L) (_ : Unit) :
  Result (Option mldsa.verify.PublicKey)
  := do
  let (a, _) := c
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let s := alloc.vec.Vec.deref p.bytes
  let s1 ← LevelInst.SET
  let o ← chain_handshake.forms.expand s1 s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val => ok (some val)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      mldsa.verify.PublicKey residual

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded::{impl core::ops::function::FnMut<(), core::option::Option<alloc::boxed::Box<mldsa::verify::PublicKey>>> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::expanded::{closure}<'_0, L>}::call_mut]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnMutTupleOptionBoxPublicKey.call_mut
  {L : Type} (LevelInst : identity.Level L)
  (state : identity.PublicKey.expanded.closure L) (_ : Unit) :
  Result ((Option mldsa.verify.PublicKey) ×
    (identity.PublicKey.expanded.closure L))
  := do
  let o ←
    identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnTupleOptionBoxPublicKey.call
      LevelInst state ()
  ok (o, state)

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded::{impl core::ops::function::FnOnce<(), core::option::Option<alloc::boxed::Box<mldsa::verify::PublicKey>>> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::expanded::{closure}<'_0, L>}::call_once]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey.call_once
  {L : Type} (LevelInst : identity.Level L)
  (c : identity.PublicKey.expanded.closure L) (_ : Unit) :
  Result (Option mldsa.verify.PublicKey)
  := do
  let (o, _) ←
    identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnMutTupleOptionBoxPublicKey.call_mut
      LevelInst c ()
  ok o

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded::{impl core::ops::function::FnOnce<(), core::option::Option<alloc::boxed::Box<mldsa::verify::PublicKey>>> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::expanded::{closure}<'_0, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.FnOnce
  (identity.PublicKey.expanded.closure L) Unit (Option mldsa.verify.PublicKey)
  := {
  call_once :=
    identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey.call_once
    LevelInst
}

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.expanded
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L) :
  Result (Option mldsa.verify.PublicKey)
  := do
  let (a, _) := self
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let o ←
    std.sync.once_lock.OnceLock.get_or_init
      (identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey
      LevelInst) p.expanded self
  core.option.Option.as_deref (core.ops.deref.DerefBoxInst
    mldsa.verify.PublicKey) o

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded::{impl core::ops::function::FnMut<(), core::option::Option<alloc::boxed::Box<mldsa::verify::PublicKey>>> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::expanded::{closure}<'_0, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnMutTupleOptionBoxPublicKey
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.FnMut
  (identity.PublicKey.expanded.closure L) Unit (Option mldsa.verify.PublicKey)
  := {
  FnOnceInst :=
    identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxPublicKey
    LevelInst
  call_mut :=
    identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnMutTupleOptionBoxPublicKey.call_mut
    LevelInst
}

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded::{impl core::ops::function::Fn<(), core::option::Option<alloc::boxed::Box<mldsa::verify::PublicKey>>> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::expanded::{closure}<'_0, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnTupleOptionBoxPublicKey
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.Fn
  (identity.PublicKey.expanded.closure L) Unit (Option mldsa.verify.PublicKey)
  := {
  FnMutInst :=
    identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnMutTupleOptionBoxPublicKey
    LevelInst
  call :=
    identity.PublicKey.expanded.closure.Insts.CoreOpsFunctionFnTupleOptionBoxPublicKey.call
    LevelInst
}

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::passes::{impl core::ops::function::FnOnce<(&'_ mldsa::verify::PublicKey,), bool> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::passes::{closure}<'_0, '_1, '_2, L>}::call_once]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.passes.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyBool.call_once
  {L : Type} (LevelInst : identity.Level L)
  (c : identity.PublicKey.passes.closure L)
  (tupled_args : mldsa.verify.PublicKey) :
  Result Bool
  := do
  let (s, s1, s2) := c
  let s3 ← identity.Signature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst s2
  chain_handshake.forms.verify tupled_args s s1 s3

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PublicKey<L>}::passes::{impl core::ops::function::FnOnce<(&'_ mldsa::verify::PublicKey,), bool> for chain_links::identity::{chain_links::identity::PublicKey<L>[TraitClause0]}::passes::{closure}<'_0, '_1, '_2, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.passes.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyBool
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.FnOnce
  (identity.PublicKey.passes.closure L) mldsa.verify.PublicKey Bool := {
  call_once :=
    identity.PublicKey.passes.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyBool.call_once
    LevelInst
}

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::passes]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.passes
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L)
  («namespace» : Slice Std.U8) (message : Slice Std.U8)
  (signature : identity.Signature L) :
  Result Bool
  := do
  let o ← identity.PublicKey.expanded LevelInst self
  core.option.Option.is_some_and
    (identity.PublicKey.passes.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyBool
    LevelInst) o («namespace», message, signature)

/-- [chain_links::identity::{impl core::clone::Clone for chain_links::identity::PublicKey<L>}::clone]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.Insts.CoreCloneClone.clone
  {L : Type} (LevelInst : identity.Level L) (self : identity.PublicKey L) :
  Result (identity.PublicKey L)
  := do
  let (a, _) := self
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  ok (a1, ())

/-- Trait implementation: [chain_links::identity::{impl core::clone::Clone for chain_links::identity::PublicKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.Insts.CoreCloneClone {L : Type} (LevelInst :
  identity.Level L) : core.clone.Clone (identity.PublicKey L) := {
  clone := identity.PublicKey.Insts.CoreCloneClone.clone LevelInst
}

/-- [chain_links::identity::{chain_links::identity::Signature<L>}::new]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Signature.new
  {L : Type} (LevelInst : identity.Level L) (bytes1 : alloc.vec.Vec Std.U8) :
  Result (identity.Signature L)
  := do
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let a ← alloc.sync.Arc.new z
  ok (a, ())

/-- [chain_links::identity::{impl core::clone::Clone for chain_links::identity::Signature<L>}::clone]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Signature.Insts.CoreCloneClone.clone
  {L : Type} (LevelInst : identity.Level L) (self : identity.Signature L) :
  Result (identity.Signature L)
  := do
  let (a, _) := self
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  ok (a1, ())

/-- Trait implementation: [chain_links::identity::{impl core::clone::Clone for chain_links::identity::Signature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Signature.Insts.CoreCloneClone {L : Type} (LevelInst :
  identity.Level L) : core.clone.Clone (identity.Signature L) := {
  clone := identity.Signature.Insts.CoreCloneClone.clone LevelInst
}

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::new::{impl core::ops::function::FnOnce<(&'_ mldsa::sign::SigningKey,), bool> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::new::{closure}<'_0, L>}::call_once]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSigningKeyBool.call_once
  {L : Type} (LevelInst : identity.Level L)
  (c : identity.PrivateKey.new.closure L) (tupled_args : mldsa.sign.SigningKey)
  :
  Result Bool
  := do
  ok c

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PrivateKey<L>}::new::{impl core::ops::function::FnOnce<(&'_ mldsa::sign::SigningKey,), bool> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::new::{closure}<'_0, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PrivateKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSigningKeyBool
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.FnOnce
  (identity.PrivateKey.new.closure L) mldsa.sign.SigningKey Bool := {
  call_once :=
    identity.PrivateKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSigningKeyBool.call_once
    LevelInst
}

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::new]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.new
  {L : Type} (LevelInst : identity.Level L) (seed : Array Std.U8 32#usize) :
  Result (identity.PrivateKey L)
  := do
  let i ← LevelInst.KEY
  let «public» ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let s ← LevelInst.SET
  let i1 ← mldsa.params.Set.sk_len s
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let secret ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «public»)
  let (v1, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) secret
  let (s2, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← LevelInst.SET
  let (made, s4, s5) ← mldsa.sign.keygen s3 seed s1 s2
  let v2 := deref_mut_back2 s5
  let secret1 := deref_mut_back1 v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) secret1
  let s6 := alloc.vec.Vec.deref v3
  let s7 ← LevelInst.SET
  let o ← mldsa.sign.SigningKey.expand s7 s6
  let signing ←
    core.option.Option.filter
      (identity.PrivateKey.new.closure.Insts.CoreOpsFunctionFnOnceTupleSharedSigningKeyBool
      LevelInst) o made
  let signing1 ←
    core.option.Option.expect signing (Rust.toStr
      "a loop of FIPS 204 passed its bound")
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let public1 := deref_mut_back s4
  let pk ← identity.PublicKey.new LevelInst public1
  let a ←
    alloc.sync.Arc.new ({ seed := z, signing := signing1, «public» := pk } :
      identity.Private L)
  ok a

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::seed]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.seed
  {L : Type} (LevelInst : identity.Level L) (self : identity.PrivateKey L) :
  Result (Array Std.U8 32#usize)
  := do
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
    32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) 
    p.seed

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::public]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.public
  {L : Type} (LevelInst : identity.Level L) (self : identity.PrivateKey L) :
  Result (identity.PublicKey L)
  := do
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
  identity.PublicKey.Insts.CoreCloneClone.clone LevelInst p.public

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked::{impl core::ops::function::Fn<(&'_ mldsa::verify::PublicKey,), core::option::Option<alloc::vec::Vec<u8>>> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::checked::{closure}<'_0, '_1, '_2, L>}::call]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnTupleSharedPublicKeyOptionVecU8.call
  {L : Type} (LevelInst : identity.Level L)
  (c : identity.PrivateKey.checked.closure L)
  (tupled_args : mldsa.verify.PublicKey) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let (pk, s, s1) := c
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global pk
  chain_handshake.forms.sign p.signing tupled_args s s1

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked::{impl core::ops::function::FnMut<(&'_ mldsa::verify::PublicKey,), core::option::Option<alloc::vec::Vec<u8>>> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::checked::{closure}<'_0, '_1, '_2, L>}::call_mut]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPublicKeyOptionVecU8.call_mut
  {L : Type} (LevelInst : identity.Level L)
  (state : identity.PrivateKey.checked.closure L)
  (args : mldsa.verify.PublicKey) :
  Result ((Option (alloc.vec.Vec Std.U8)) ×
    (identity.PrivateKey.checked.closure L))
  := do
  let o ←
    identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnTupleSharedPublicKeyOptionVecU8.call
      LevelInst state args
  ok (o, state)

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked::{impl core::ops::function::FnOnce<(&'_ mldsa::verify::PublicKey,), core::option::Option<alloc::vec::Vec<u8>>> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::checked::{closure}<'_0, '_1, '_2, L>}::call_once]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyOptionVecU8.call_once
  {L : Type} (LevelInst : identity.Level L)
  (c : identity.PrivateKey.checked.closure L) (pk : mldsa.verify.PublicKey) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let (o, _) ←
    identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPublicKeyOptionVecU8.call_mut
      LevelInst c pk
  ok o

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked::{impl core::ops::function::FnOnce<(&'_ mldsa::verify::PublicKey,), core::option::Option<alloc::vec::Vec<u8>>> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::checked::{closure}<'_0, '_1, '_2, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyOptionVecU8
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.FnOnce
  (identity.PrivateKey.checked.closure L) mldsa.verify.PublicKey (Option
  (alloc.vec.Vec Std.U8)) := {
  call_once :=
    identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyOptionVecU8.call_once
    LevelInst
}

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.checked
  {L : Type} (LevelInst : identity.Level L) (self : identity.PrivateKey L)
  (faulted : Bool) («namespace» : Slice Std.U8) (message : Slice Std.U8) :
  Result ((Option (alloc.vec.Vec Std.U8)) × Bool)
  := do
  if faulted
  then ok (none, true)
  else
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self
    let o ← identity.PublicKey.expanded LevelInst p.public
    let signature ←
      core.option.Option.and_then
        (identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyOptionVecU8
        LevelInst) o (self, «namespace», message)
    let faulted1 := core.option.Option.is_none signature
    ok (signature, faulted1)

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked::{impl core::ops::function::FnMut<(&'_ mldsa::verify::PublicKey,), core::option::Option<alloc::vec::Vec<u8>>> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::checked::{closure}<'_0, '_1, '_2, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPublicKeyOptionVecU8
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.FnMut
  (identity.PrivateKey.checked.closure L) mldsa.verify.PublicKey (Option
  (alloc.vec.Vec Std.U8)) := {
  FnOnceInst :=
    identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnOnceTupleSharedPublicKeyOptionVecU8
    LevelInst
  call_mut :=
    identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPublicKeyOptionVecU8.call_mut
    LevelInst
}

/-- Trait implementation: [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked::{impl core::ops::function::Fn<(&'_ mldsa::verify::PublicKey,), core::option::Option<alloc::vec::Vec<u8>>> for chain_links::identity::{chain_links::identity::PrivateKey<L>[TraitClause0]}::checked::{closure}<'_0, '_1, '_2, L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnTupleSharedPublicKeyOptionVecU8
  {L : Type} (LevelInst : identity.Level L) : core.ops.function.Fn
  (identity.PrivateKey.checked.closure L) mldsa.verify.PublicKey (Option
  (alloc.vec.Vec Std.U8)) := {
  FnMutInst :=
    identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnMutTupleSharedPublicKeyOptionVecU8
    LevelInst
  call :=
    identity.PrivateKey.checked.closure.Insts.CoreOpsFunctionFnTupleSharedPublicKeyOptionVecU8.call
    LevelInst
}

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::signed]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.signed
  {L : Type} (LevelInst : identity.Level L) (self : identity.PrivateKey L)
  (faulted : Bool) («namespace» : Slice Std.U8) (message : Slice Std.U8) :
  Result ((Option (identity.Signature L)) × Bool)
  := do
  let (o, faulted1) ←
    identity.PrivateKey.checked LevelInst self faulted «namespace» message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← identity.Signature.new LevelInst val
    ok (some s, faulted1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (identity.Signature L) residual
    ok (o1, faulted1)

/-- [chain_links::identity::{impl core::clone::Clone for chain_links::identity::PrivateKey<L>}::clone]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.Insts.CoreCloneClone.clone
  {L : Type} (LevelInst : identity.Level L) (self : identity.PrivateKey L) :
  Result (identity.PrivateKey L)
  := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone self
  ok a

/-- Trait implementation: [chain_links::identity::{impl core::clone::Clone for chain_links::identity::PrivateKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PrivateKey.Insts.CoreCloneClone {L : Type} (LevelInst :
  identity.Level L) : core.clone.Clone (identity.PrivateKey L) := {
  clone := identity.PrivateKey.Insts.CoreCloneClone.clone LevelInst
}

/-- [chain_links::identity::{chain_links::identity::Name<L>}::passes]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.passes
  {L : Type} (LevelInst : identity.Level L) (self : identity.Name L)
  («namespace» : Slice Std.U8) (message : Slice Std.U8)
  (signature : identity.NamedSignature L) :
  Result Bool
  := do
  let s ← identity.Name.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let s1 ←
    identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst
      signature
  let s2 ← LevelInst.SET
  chain_handshake.forms.verify_named s2 s «namespace» message s1

/-- [chain_links::identity::{impl core::clone::Clone for chain_links::identity::Name<L>}::clone]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name.Insts.CoreCloneClone.clone
  {L : Type} (LevelInst : identity.Level L) (self : identity.Name L) :
  Result (identity.Name L)
  := do
  ok self

/-- Trait implementation: [chain_links::identity::{impl core::clone::Clone for chain_links::identity::Name<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Name.Insts.CoreCloneClone {L : Type} (LevelInst : identity.Level
  L) : core.clone.Clone (identity.Name L) := {
  clone := identity.Name.Insts.CoreCloneClone.clone LevelInst
}

/-- Trait implementation: [chain_links::identity::{impl core::marker::Copy for chain_links::identity::Name<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.Name.Insts.CoreMarkerCopy {L : Type} (LevelInst : identity.Level
  L) : core.marker.Copy (identity.Name L) := {
  cloneInst := identity.Name.Insts.CoreCloneClone LevelInst
}

/-- [chain_links::identity::{chain_links::identity::NamedSignature<L>}::new]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature.new
  {L : Type} (LevelInst : identity.Level L) (bytes1 : alloc.vec.Vec Std.U8) :
  Result (identity.NamedSignature L)
  := do
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) bytes1
  let a ← alloc.sync.Arc.new z
  ok (a, ())

/-- [chain_links::identity::{chain_links::identity::NamedSignature<L>}::signer]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature.signer
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedSignature L)
  («namespace» : Slice Std.U8) (message : Slice Std.U8) :
  Result (Option (identity.Name L))
  := do
  let s ←
    identity.NamedSignature.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst self
  let i ← LevelInst.KEY
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) s { «end» := i }
  let «name» ← identity.Name.of LevelInst s1
  let b ← identity.Name.passes LevelInst «name» «namespace» message self
  core.bool.Bool.then_some b «name»

/-- [chain_links::identity::{impl core::clone::Clone for chain_links::identity::NamedSignature<L>}::clone]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature.Insts.CoreCloneClone.clone
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedSignature L)
  :
  Result (identity.NamedSignature L)
  := do
  let (a, _) := self
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  ok (a1, ())

/-- Trait implementation: [chain_links::identity::{impl core::clone::Clone for chain_links::identity::NamedSignature<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedSignature.Insts.CoreCloneClone {L : Type} (LevelInst :
  identity.Level L) : core.clone.Clone (identity.NamedSignature L) := {
  clone := identity.NamedSignature.Insts.CoreCloneClone.clone LevelInst
}

/-- [chain_links::identity::{chain_links::identity::NamedKey<L>}::public]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedKey.public
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedKey L) :
  Result (identity.Name L)
  := do
  ok self.name

/-- [chain_links::identity::{chain_links::identity::NamedKey<L>}::signed]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedKey.signed
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedKey L)
  (faulted : Bool) («namespace» : Slice Std.U8) (message : Slice Std.U8) :
  Result ((Option (identity.NamedSignature L)) × Bool)
  := do
  let (o, faulted1) ←
    identity.PrivateKey.checked LevelInst self.key faulted «namespace» message
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← LevelInst.KEY
    let i1 ← LevelInst.SIGNATURE
    let i2 ← i + i1
    let bytes1 := alloc.vec.Vec.with_capacity Std.U8 i2
    let a := self.key
    let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let s ←
      identity.PublicKey.Insts.CoreOpsDerefDerefSliceU8.deref LevelInst
        p.public
    let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s
    let s1 := alloc.vec.Vec.deref val
    let bytes3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes2 s1
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) val
    let ns ← identity.NamedSignature.new LevelInst bytes3
    ok (some ns, faulted1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let o1 ←
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (identity.NamedSignature L) residual
    ok (o1, faulted1)

/-- [chain_links::identity::{impl core::convert::From<chain_links::identity::PrivateKey<L>> for chain_links::identity::NamedKey<L>}::from]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedKey.Insts.CoreConvertFromPrivateKey.from
  {L : Type} (LevelInst : identity.Level L) (key : identity.PrivateKey L) :
  Result (identity.NamedKey L)
  := do
  let p ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global key
  let «name» ← identity.PublicKey.name LevelInst p.public
  ok { key := key, «name» }

/-- Trait implementation: [chain_links::identity::{impl core::convert::From<chain_links::identity::PrivateKey<L>> for chain_links::identity::NamedKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedKey.Insts.CoreConvertFromPrivateKey {L : Type} (LevelInst :
  identity.Level L) : core.convert.From (identity.NamedKey L)
  (identity.PrivateKey L) := {
  «from» := identity.NamedKey.Insts.CoreConvertFromPrivateKey.from LevelInst
}

/-- [chain_links::identity::{impl core::clone::Clone for chain_links::identity::NamedKey<L>}::clone]:
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedKey.Insts.CoreCloneClone.clone
  {L : Type} (LevelInst : identity.Level L) (self : identity.NamedKey L) :
  Result (identity.NamedKey L)
  := do
  let pk ← identity.PrivateKey.Insts.CoreCloneClone.clone LevelInst self.key
  ok { self with key := pk }

/-- Trait implementation: [chain_links::identity::{impl core::clone::Clone for chain_links::identity::NamedKey<L>}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.NamedKey.Insts.CoreCloneClone {L : Type} (LevelInst :
  identity.Level L) : core.clone.Clone (identity.NamedKey L) := {
  clone := identity.NamedKey.Insts.CoreCloneClone.clone LevelInst
}

end chain_links
