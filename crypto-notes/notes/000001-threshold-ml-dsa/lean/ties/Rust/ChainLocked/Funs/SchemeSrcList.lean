-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_scheme::list::{impl core::clone::Clone for chain_scheme::list::List}::clone]:
    Source: 'scheme/src/list.rs' -/
def _root_.chain_locked.chain_scheme.list.List.Insts.CoreCloneClone.clone
  (self : chain_scheme.list.List) : Result chain_scheme.list.List := do
  let b ← bytes.bytes.Bytes.Insts.CoreCloneClone.clone self
  ok b

/-- [chain_scheme::list::{impl core::cmp::PartialEq<chain_scheme::list::List> for chain_scheme::list::List}::eq]:
    Source: 'scheme/src/list.rs' -/
def _root_.chain_locked.chain_scheme.list.List.Insts.CoreCmpPartialEqList.eq
  (self : chain_scheme.list.List) (other : chain_scheme.list.List) :
  Result Bool
  := do
  bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq self other

/-- Trait implementation: [chain_scheme::list::{impl core::cmp::PartialEq<chain_scheme::list::List> for chain_scheme::list::List}]
    Source: 'scheme/src/list.rs' -/
@[reducible]
impl_def chain_scheme.list.List.Insts.CoreCmpPartialEqList : core.cmp.PartialEq
  chain_scheme.list.List chain_scheme.list.List := {
  eq := chain_scheme.list.List.Insts.CoreCmpPartialEqList.eq
  ne := core.cmp.PartialEq.ne.trait_default
    chain_scheme.list.List.Insts.CoreCmpPartialEqList
}

/-- [chain_scheme::list::{chain_scheme::list::List}::bytes]:
    Source: 'scheme/src/list.rs' -/
def _root_.chain_locked.chain_scheme.list.List.bytes
  (self : chain_scheme.list.List) : Result bytes.bytes.Bytes := do
  ok self

end chain_locked
