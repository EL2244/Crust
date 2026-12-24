-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.BooleanLinked
import Rust.FlatVerify203.Funs.Claims
import Rust.FlatVerify203.Funs.Held
import Rust.FlatVerify203.Funs.Keys
import Rust.FlatVerify203.Funs.Lib
import Rust.FlatVerify203.Funs.Object
import Rust.FlatVerify203.Funs.Opening
import Rust.FlatVerify203.Funs.Pins
import Rust.FlatVerify203.Funs.Primes
import Rust.FlatVerify203.Funs.Run
import Rust.FlatVerify203.Funs.Statement
import Rust.FlatVerify203.Funs.StatementHeld
import Rust.FlatVerify203.Funs.TranscriptWhole
import Rust.FlatVerify203.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_203

variable [X : aggregate_flat_verify_203.Ext]

/-- [aggregate_flat_verify_203::held::level3::claims]:
    Source: 'aggregate/flat-verify/src/held/level3.rs' -/
def _root_.aggregate_flat_verify_203.held.level3.claims
  (tr : transcript.whole.Reader) (st : statement.held.Statement)
  (bits : link.BitClaim) (sample : claims.Sample) :
  Result ((core.result.Result (alloc.vec.Vec claims.Claim) Refusal) ×
    transcript.whole.Reader)
  := do
  match st.pin.form with
  | pins.Form.Whole =>
    let (r, tr1) ← boolean.linked.verify tr st bits (some sample)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let one ← alloc.vec.Vec.push (alloc.vec.Vec.new claims.Claim) val
      ok (core.result.Result.Ok one, tr1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec claims.Claim) (core.convert.FromSame Refusal) residual
      ok (r1, tr1)
  | pins.Form.Half =>
    let v ← claims.half_claims bits sample
    ok (core.result.Result.Ok v, tr)

/-- [aggregate_flat_verify_203::held::level3::rest]:
    Source: 'aggregate/flat-verify/src/held/level3.rs' -/
def _root_.aggregate_flat_verify_203.held.level3.rest
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (st : statement.held.Statement) (root : Array Std.U64 6#usize)
  (bits : link.BitClaim) (sample : claims.Sample) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let (r, tr1) ← held.level3.claims tr st bits sample
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← statement.held.Statement.slots st
    let s := alloc.vec.Vec.deref val
    let (r1, tr2) ← opening.verify runRunnerInst tr1 st.pin i root s run1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      transcript.whole.Reader.finish tr2
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_203::held::level3::first]:
    Source: 'aggregate/flat-verify/src/held/level3.rs' -/
def _root_.aggregate_flat_verify_203.held.level3.first
  (tr : transcript.whole.Reader) (pin : pins.Pin) :
  Result ((core.result.Result ((Array Std.U64 6#usize) × claims.Sample)
    Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ← transcript.whole.Reader.words tr statement.SALT
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, tr2) ← transcript.whole.Reader.read_root tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (slot, tr3) ← transcript.whole.Reader.draw_es tr2 pin.n
      let i ← pins.Form.log_words pin.form
      let (word, tr4) ← transcript.whole.Reader.draw_es tr3 i
      let (r2, tr5) ← transcript.whole.Reader.read_e tr4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (val, { slot, word, value := val1 }), tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U64 6#usize) × claims.Sample) (core.convert.FromSame
            Refusal) residual
        ok (r3, tr5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U64 6#usize) × claims.Sample) (core.convert.FromSame
          Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U64 6#usize) × claims.Sample) (core.convert.FromSame
        Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_203::held::level3::check]:
    Source: 'aggregate/flat-verify/src/held/level3.rs' -/
def _root_.aggregate_flat_verify_203.held.level3.check
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (proof : Slice Std.U64) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let v ← statement.held.Statement.words st
  let s := alloc.vec.Vec.deref v
  let tr ← transcript.whole.Reader.keyed st.pin.byte s proof
  let (r, tr1) ← held.level3.first tr st.pin
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (root, sample) := val
    let (r1, tr2) ← primes.rounds tr1 st.pin
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ← held.linked runRunnerInst tr2 st val1 run1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (link1, sides1) := val2
        let r3 ←
          held.level3.rest runRunnerInst tr3 st root link1.bits sample run1
        let r4 ← held.leaves runRunnerInst st val1 link1 sides1 run1
        let r5 ← run.paired r3 r4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok ())
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Refusal) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_203::held::level3::verify]:
    Source: 'aggregate/flat-verify/src/held/level3.rs' -/
def _root_.aggregate_flat_verify_203.held.level3.verify
  {T0 : Type} {T1 : Type} (statementheldTextsInst : statement.held.Texts T0)
  (runRunnerInst : run.Runner T1) (form : pins.Form) (held1 : keys.Held)
  (messages : T0) (object1 : Slice Std.U8) (run1 : T1) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Refused)
  := do
  let s ← keys.Held.impl.keys held1
  let i := Slice.len s
  let r ← object.Object.parse form object1 i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue o =>
    let s1 := alloc.vec.Vec.deref o.indices
    let r1 ←
      statement.held.Hashed.new
        (run.Checked.Insts.Aggregate_flat_verify_203RunRunner runRunnerInst)
        statementheldTextsInst run1 o.pin held1 s1 messages o.w1 o.ct
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r2 ← need (¬ o.long) check.Check.ProofLong
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 := alloc.vec.Vec.deref o.indices
        let s3 ←
          statement.held.Statement.new o.pin held1 o.bitmap s2 o.w1 o.ct val
        let s4 := alloc.vec.Vec.deref o.proof
        let r3 ←
          held.level3.check
            (run.Checked.Insts.Aggregate_flat_verify_203RunRunner
            runRunnerInst) s3 s4 run1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok o.indices)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.Usize) Refused.Insts.CoreConvertFromRefusal
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.Usize) Refused.Insts.CoreConvertFromRefusal
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.Usize) (core.convert.FromSame Refused) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame Refused) residual

end aggregate_flat_verify_203
