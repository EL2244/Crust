-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainRelay.Types
import Rust.ChainRelay.Ext
import Rust.Std.Extra.NonZero
import Rust.Std.Extra.NonZeroMore
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

variable [X : Ext]

/-- Trait implementation: [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroU32Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_relay.core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone :
  core.clone.Clone core.num.niche_types.NonZeroU32Inner := {
  clone := core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [core::num::niche_types::{impl core::clone::Clone for core::num::niche_types::NonZeroU64Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_relay.core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone :
  core.clone.Clone core.num.niche_types.NonZeroU64Inner := {
  clone := core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [core::num::niche_types::{impl core::marker::Copy for core::num::niche_types::NonZeroU32Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_relay.core.num.niche_types.NonZeroU32Inner.Insts.CoreMarkerCopy :
  core.marker.Copy core.num.niche_types.NonZeroU32Inner := {
  cloneInst := core.num.niche_types.NonZeroU32Inner.Insts.CoreCloneClone
}

/-- Trait implementation: [core::num::niche_types::{impl core::marker::Copy for core::num::niche_types::NonZeroU64Inner}]
    Source: 'core/src/num/niche_types.rs' -/
@[reducible]
def _root_.chain_relay.core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy :
  core.marker.Copy core.num.niche_types.NonZeroU64Inner := {
  cloneInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone
}

end chain_relay
