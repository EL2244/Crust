-- Written by code/translate.sh from the crate chain-links. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Handshake.Funs
import Rust.MldsaListed.Funs
import Rust.ChainLinks.Models.Once
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_links

/-- [core::marker::PhantomData]
    Source: 'core/src/marker.rs' -/
@[reducible]
def _root_.chain_links.core.marker.PhantomData (T : Type) := Unit

/-- [chain_links::frames::Bounds]
    Source: 'links/src/frames.rs' -/
structure frames.Bounds where
  hello : Std.U32
  syn : Std.U32
  syn_ack : Std.U32
  ack : Std.U32

/-- Trait declaration: [chain_links::identity::Level]
    Source: 'links/src/identity.rs' -/
structure identity.Level (Self : Type) where
  SET : Result mldsa.params.Set
  KEY : Result Std.Usize
  SIGNATURE : Result Std.Usize

/-- [chain_links::identity::MlDsa44]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.MlDsa44 := Unit

/-- [chain_links::identity::MlDsa65]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.MlDsa65 := Unit

/-- [chain_links::identity::MlDsa87]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.MlDsa87 := Unit

/-- [chain_links::identity::Public]
    Source: 'links/src/identity.rs' -/
structure identity.Public where
  bytes : alloc.vec.Vec Std.U8
  expanded : std.sync.once_lock.OnceLock (Option mldsa.verify.PublicKey)

/-- [chain_links::identity::PublicKey]
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey (L : Type) :=
  alloc.sync.Arc identity.Public × core.marker.PhantomData L

/-- [chain_links::identity::Signature]
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Signature (L : Type) :=
  alloc.sync.Arc (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
  core.marker.PhantomData L

/-- [chain_links::identity::Name]
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.Name (L : Type) :=
  Array Std.U8 48#usize × core.marker.PhantomData L

/-- [chain_links::identity::NamedSignature]
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.NamedSignature (L : Type) :=
  alloc.sync.Arc (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) ×
  core.marker.PhantomData L

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::expanded::{closure}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PublicKey.expanded.closure (L : Type) := identity.PublicKey L

/-- [chain_links::identity::{chain_links::identity::PublicKey<L>}::passes::{closure}]
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PublicKey.passes.closure (L : Type) :=
  Slice Std.U8 × Slice Std.U8 × identity.Signature L

/-- [chain_links::identity::Private]
    Source: 'links/src/identity.rs' -/
structure identity.Private (L : Type) where
  seed : zeroize.Zeroizing (Array Std.U8 32#usize)
  signing : mldsa.sign.SigningKey
  «public» : identity.PublicKey L

/-- [chain_links::identity::PrivateKey]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PrivateKey (L : Type) := alloc.sync.Arc (identity.Private L)

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::new::{closure}]
    Source: 'links/src/identity.rs' -/
@[reducible]
def _root_.chain_links.identity.PrivateKey.new.closure (L : Type) := Bool

/-- [chain_links::identity::{chain_links::identity::PrivateKey<L>}::checked::{closure}]
    Source: 'links/src/identity.rs' -/
def _root_.chain_links.identity.PrivateKey.checked.closure (L : Type) :=
  identity.PrivateKey L × Slice Std.U8 × Slice Std.U8

/-- [chain_links::identity::NamedKey]
    Source: 'links/src/identity.rs' -/
structure identity.NamedKey (L : Type) where
  key : identity.PrivateKey L
  «name» : identity.Name L

end chain_links
