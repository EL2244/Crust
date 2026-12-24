-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.YedomaRelease.Types
import Rust.YedomaEngine.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Engine]

/-- [yedoma::party::release::{yedoma::party::Party}::present_hash]:
    Source: 'yedoma/src/party/release.rs' -/
def _root_.yedoma.party.release.Party.present_hash
  (self : party.Party) : Result (Option (Array Std.U8 48#usize)) := do
  match self.flight with
  | none => ok none
  | some f =>
    let i := alloc.vec.Vec.len f.script.tries
    if f.script.current >= i
    then ok none
    else
      let out := Array.repeat 48#usize 0#u8
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try)
          f.script.tries f.script.current
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) t.c_tilde
          { «end» := 48#usize }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let out1 := to_slice_mut_back s2
      ok (some out1)

/-- [yedoma::party::release::{yedoma::party::Party}::sign_and_tell]:
    Source: 'yedoma/src/party/release.rs' -/
def _root_.yedoma.party.release.Party.sign_and_tell
  (self : party.Party) (approval : Option party.Approval)
  (message : Slice Std.U8) :
  Result ((core.result.Result ((alloc.vec.Vec Std.U8) × (Option (Array Std.U8
    48#usize))) seed_engine.Abort) × party.Party)
  := do
  let present ← party.release.Party.present_hash self
  let (r, self1) ← party.Party.sign self approval message
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize message 0#usize
    let (self2, released) ←
      if i = party.REPLY
      then
        let released1 := core.option.Option.is_none self1.flight
        ok (self1, released1)
      else ok (self1, false)
    if released
    then ok (core.result.Result.Ok (val, present), self2)
    else ok (core.result.Result.Ok (val, none), self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec Std.U8) × (Option (Array Std.U8 48#usize)))
        (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self1)

end yedoma
