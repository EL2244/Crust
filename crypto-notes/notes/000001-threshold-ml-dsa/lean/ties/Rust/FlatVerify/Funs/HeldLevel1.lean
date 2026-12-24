-- Written by code/translate.sh from the crate aggregate-flat-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify.Types
import Rust.FlatVerify.Funs.BooleanLinked
import Rust.FlatVerify.Funs.E
import Rust.FlatVerify.Funs.Held
import Rust.FlatVerify.Funs.Keys
import Rust.FlatVerify.Funs.Lib
import Rust.FlatVerify.Funs.Object
import Rust.FlatVerify.Funs.Pins
import Rust.FlatVerify.Funs.Primes
import Rust.FlatVerify.Funs.Run
import Rust.FlatVerify.Funs.StatementHeld
import Rust.FlatVerify.Funs.TranscriptSubfield
import Rust.FlatVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify

variable [X : aggregate_flat_verify.Ext]

/-- [aggregate_flat_verify::held::level1::open]:
    Source: 'aggregate/flat-verify/src/held/level1.rs' -/
def _root_.aggregate_flat_verify.held.level1.open
  (tr : transcript.subfield.Reader) (pin : pins.Pin) (slots : Std.Usize)
  (first : aggregate_verify.outer.shared.First) (c : claims.Claim) :
  Result ((core.result.Result Unit Refusal) × transcript.subfield.Reader)
  := do
  match c.bits with
  | claims.BitWeights.Eq bit =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
        c.slot { «end» := pin.opening.row_slot_bits }
    let s1 := alloc.vec.Vec.deref c.word
    let v ← joined e.E.Insts.CoreMarkerCopy s s1
    let s2 := alloc.vec.Vec.deref v
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice e.E)
        c.slot { start := pin.opening.row_slot_bits }
    let point ← joined e.E.Insts.CoreMarkerCopy s2 s3
    let shapes ← pins.level1.Pin.shapes pin
    let s4 := alloc.vec.Vec.deref shapes
    let i ← pins.level1.Pin.columns pin slots
    let s5 := alloc.vec.Vec.deref point
    let s6 := alloc.vec.Vec.deref bit
    transcript.subfield.Reader.open tr (s4, i) first (s5, s6) c.value
  | claims.BitWeights.Word =>
    ok (core.result.Result.Err check.Check.ClaimOnWords, tr)

/-- [aggregate_flat_verify::held::level1::rest]:
    Source: 'aggregate/flat-verify/src/held/level1.rs' -/
def _root_.aggregate_flat_verify.held.level1.rest
  (tr : transcript.subfield.Reader) (st : statement.held.Statement)
  (first : aggregate_verify.outer.shared.First) (bits : link.BitClaim) :
  Result (core.result.Result Unit Refusal)
  := do
  let (r, tr1) ← boolean.linked.verify tr st bits none
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← statement.held.Statement.slots st
    let (r1, tr2) ← held.level1.open tr1 st.pin i first val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      transcript.subfield.Reader.finish tr2
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify::held::level1::last]:
    Source: 'aggregate/flat-verify/src/held/level1.rs' -/
def _root_.aggregate_flat_verify.held.level1.last
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.subfield.Reader)
  (st : statement.held.Statement) (first : aggregate_verify.outer.shared.First)
  (points : primes.Rounds) (link1 : link.held.Link)
  (sides1 : primes.held.Sides) (run1 : T0) :
  Result (core.result.Result (Unit × Unit) Refusal)
  := do
  let r ← held.level1.rest tr st first link1.bits
  let r1 ← held.leaves runRunnerInst st points link1 sides1 run1
  run.paired r r1

/-- [aggregate_flat_verify::held::level1::first]:
    Source: 'aggregate/flat-verify/src/held/level1.rs' -/
def _root_.aggregate_flat_verify.held.level1.first
  (tr : transcript.subfield.Reader) :
  Result ((core.result.Result aggregate_verify.outer.shared.First Refusal) ×
    transcript.subfield.Reader)
  := do
  let (r, tr1) ← transcript.subfield.Reader.words tr 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    transcript.subfield.Reader.impl.first tr1
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        aggregate_verify.outer.shared.First (core.convert.FromSame Refusal)
        residual
    ok (r1, tr1)

/-- [aggregate_flat_verify::held::level1::check]:
    Source: 'aggregate/flat-verify/src/held/level1.rs' -/
def _root_.aggregate_flat_verify.held.level1.check
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (proof : Slice Std.U64) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let v ← statement.held.Statement.words st
  let s := alloc.vec.Vec.deref v
  let i ← pins.level1.Pin.nonce_bits st.pin
  let r ← transcript.subfield.Reader.over st.pin.byte s i proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue r1 =>
    let (r2, tr) ← held.level1.first r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r3, tr1) ← primes.rounds tr st.pin
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (r4, tr2) ← held.linked runRunnerInst tr1 st val1 run1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let (link1, sides1) := val2
          let r5 ←
            held.level1.last runRunnerInst tr2 st val val1 link1 sides1 run1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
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
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify::held::level1::verify]:
    Source: 'aggregate/flat-verify/src/held/level1.rs' -/
def _root_.aggregate_flat_verify.held.level1.verify
  {T0 : Type} {T1 : Type} (statementheldTextsInst : statement.held.Texts T0)
  (runRunnerInst : run.Runner T1) (form : pins.level1.Kind) (held1 : keys.Held)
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
        (run.Checked.Insts.Aggregate_flat_verifyRunRunner runRunnerInst)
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
          held.level1.check (run.Checked.Insts.Aggregate_flat_verifyRunRunner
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

end aggregate_flat_verify
