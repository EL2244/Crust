-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Claims
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.Opening
import Rust.FlatVerifyRegistered.Funs.Pins
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::opening::verify]:
    Source: 'aggregate/flat-verify/src/registered/opening.rs' -/
def _root_.aggregate_flat_verify_registered.registered.opening.verify
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (pin : pins.registered.RegisteredPin) (slots : Std.Usize)
  (roots : Array (Array Std.U64 4#usize) 2#usize) (first : claims.Claim)
  (second : Slice claims.Claim) (run1 : T0) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader)
  := do
  let i := Slice.len second
  let r ← need (i = 3#usize) check.Check.ClassShape
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← Array.index_usize roots 0#usize
    let a1 ← Array.index_usize roots 1#usize
    let s ← core.slice.raw.from_ref first
    opening.verify_joined runRunnerInst tr pin slots
      (Array.make 2#usize [ a, a1 ]) s second run1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
    ok (r1, tr)

/-- [aggregate_flat_verify_registered::registered::opening::claims]:
    Source: 'aggregate/flat-verify/src/registered/opening.rs' -/
def _root_.aggregate_flat_verify_registered.registered.opening.claims
  (sample : claims.Sample) (entries : link.BitClaim) (records : link.BitClaim)
  :
  Result (alloc.vec.Vec claims.Claim)
  := do
  let claims1 ← claims.half_claims entries sample
  let v ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone records.slot
  let v1 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone records.word
  let v2 ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone records.bit
  alloc.vec.Vec.push claims1
    ({
       slot := v,
       word := v1,
       bits := (claims.BitWeights.Eq v2),
       value := records.value
     } : claims.Claim)

/-- [aggregate_flat_verify_registered::registered::opening::sample]:
    Source: 'aggregate/flat-verify/src/registered/opening.rs' -/
def _root_.aggregate_flat_verify_registered.registered.opening.sample
  (tr : transcript.whole.Reader) (pin : pins.registered.RegisteredPin) :
  Result ((core.result.Result ((Array Std.U64 4#usize) × claims.Sample)
    Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_root tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← pins.registered.RegisteredPin.log_entries pin
    let (slot, tr2) ← transcript.whole.Reader.draw_es tr1 i
    let (word, tr3) ←
      transcript.whole.Reader.draw_es tr2 registered.LOG_ENTRY_WORDS
    let (r1, tr4) ← transcript.whole.Reader.read_e tr3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (val, { slot, word, value := val1 }), tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U64 4#usize) × claims.Sample) (core.convert.FromSame
          Refusal) residual
      ok (r2, tr4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U64 4#usize) × claims.Sample) (core.convert.FromSame
        Refusal) residual
    ok (r1, tr1)

end aggregate_flat_verify_registered
