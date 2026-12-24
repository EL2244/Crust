-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.ChainLocked.Types
import Rust.ChainLocked.Models
import Rust.ChainLocked.Ext
import Rust.ChainLocked.Funs.Record
import Rust.ChainLocked.Funs.Session
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

variable [X : Ext]

/-- [chain_locked::client::{chain_locked::client::Keys}::new]:
    Source: 'locked/src/client.rs' -/
def _root_.chain_locked.client.Keys.new
  (committee : chain_core.committee.Committee) (domain : Array Std.U8 48#usize)
  (epoch : Std.U64) (card : Slice Std.U8) :
  Result (Option client.Keys)
  := do
  let i ← chain_core.committee.Committee.size committee
  let i1 ← chain_core.committee.faults i
  let i2 ← i1 + 1#usize
  let o ← record.vouched committee domain epoch i2 card
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, «end») := val
    let i3 ← chain_core.committee.Committee.size committee
    let r ← freshet.setting.Setting.new i3
    let o1 ← core.result.Result.ok r
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let r1 ← freshet.card.Carded.read val1 card
      let o2 ← core.result.Result.ok r1
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (carded, _) := val2
        let i4 := Slice.len card
        if «end» = i4
        then ok (some { domain, epoch, carded })
        else ok none
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          client.Keys residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        client.Keys residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      client.Keys residual

/-- [chain_locked::client::{chain_locked::client::Keys}::is_final]:
    Source: 'locked/src/client.rs' -/
def _root_.chain_locked.client.Keys.is_final
  (self : client.Keys) (length : Std.U64) (header : chain_core.header.Header)
  (view : Std.U64) (parent : Std.U64) (finalization : Slice Std.U8) :
  Result Bool
  := do
  let a ← chain_core.header.Header.digest header
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  if length >= 2#u64
  then
    let b ← chain_core.header.is_last length header.height
    if b
    then ok false
    else
      let b1 ← chain_core.header.Header.is_turn header
      if b1
      then ok false
      else
        let b2 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            header.domain self.domain
        if b2
        then
          let i ← chain_core.header.epoch length header.height
          if i = self.epoch
          then
            let v1 ←
              session.message self.domain
                { epoch := self.epoch, view, parent, payload := v }
            let s1 := alloc.vec.Vec.deref v1
            freshet.card.Carded.verify self.carded s1 finalization
          else ok false
        else ok false
  else ok false

end chain_locked
