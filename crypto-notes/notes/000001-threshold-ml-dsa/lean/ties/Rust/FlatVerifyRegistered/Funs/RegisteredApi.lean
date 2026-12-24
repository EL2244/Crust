-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Boolean
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.Object
import Rust.FlatVerifyRegistered.Funs.Pins
import Rust.FlatVerifyRegistered.Funs.Primes
import Rust.FlatVerifyRegistered.Funs.RegisteredHeader
import Rust.FlatVerifyRegistered.Funs.RegisteredLink
import Rust.FlatVerifyRegistered.Funs.RegisteredOpened
import Rust.FlatVerifyRegistered.Funs.RegisteredOpening
import Rust.FlatVerifyRegistered.Funs.RegisteredRounds
import Rust.FlatVerifyRegistered.Funs.RegisteredStatement
import Rust.FlatVerifyRegistered.Funs.RegisteredTree
import Rust.FlatVerifyRegistered.Funs.Run
import Rust.FlatVerifyRegistered.Funs.Statement
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::api::first]:
    Source: 'aggregate/flat-verify/src/registered/api.rs' -/
def _root_.aggregate_flat_verify_registered.registered.api.first
  (tr : transcript.whole.Reader) (base : pins.Pin) :
  Result ((core.result.Result ((Array Std.U64 4#usize) × claims.Sample)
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
      let (slot, tr3) ← transcript.whole.Reader.draw_es tr2 base.n
      let i ← pins.Form.log_words base.form
      let (word, tr4) ← transcript.whole.Reader.draw_es tr3 i
      let (r2, tr5) ← transcript.whole.Reader.read_e tr4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok (val, { slot, word, value := val1 }), tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((Array Std.U64 4#usize) × claims.Sample) (core.convert.FromSame
            Refusal) residual
        ok (r3, tr5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((Array Std.U64 4#usize) × claims.Sample) (core.convert.FromSame
          Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((Array Std.U64 4#usize) × claims.Sample) (core.convert.FromSame
        Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::registered::api::rest]:
    Source: 'aggregate/flat-verify/src/registered/api.rs' -/
def _root_.aggregate_flat_verify_registered.registered.api.rest
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.whole.Reader)
  (st : registered.statement.Statement)
  (c1 : ((Array Std.U64 4#usize) × claims.Sample))
  (c2 : ((Array Std.U64 4#usize) × claims.Sample))
  (link1 : registered.link.Link) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let s := Slice.len st.indices
  let (a, s1) := c1
  let (r, tr1) ←
    boolean.verify_registered tr st.pin.base.n s st.public link1.bits s1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (a1, s2) := c2
    let second ← registered.opening.claims s2 link1.entries link1.records
    let i ← registered.statement.Statement.slots st
    let s3 := alloc.vec.Vec.deref second
    let (r1, tr2) ←
      registered.opening.verify runRunnerInst tr1 st.pin i
        (Array.make 2#usize [ a, a1 ]) val s3 run1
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

/-- [aggregate_flat_verify_registered::registered::api::equations]:
    Source: 'aggregate/flat-verify/src/registered/api.rs' -/
def _root_.aggregate_flat_verify_registered.registered.api.equations
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (places : registered.rounds.Places) (sides1 : registered.rounds.Sides)
  (folds : registered.rounds.Folds) (link1 : registered.link.Link) (run1 : T0)
  :
  Result (core.result.Result Unit Refusal)
  := do
  let r ← registered.Opened.check folds.opened
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    registered.rounds.require runRunnerInst places sides1 folds link1.fold_rows
      run1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::api::leaves]:
    Source: 'aggregate/flat-verify/src/registered/api.rs' -/
def _root_.aggregate_flat_verify_registered.registered.api.leaves
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (st : registered.statement.Statement) (points : primes.Rounds)
  (sides1 : registered.rounds.Sides) (folds : registered.rounds.Folds)
  (link1 : registered.link.Link) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let s := alloc.vec.Vec.deref sides1.ring_weights
  let s1 := alloc.vec.Vec.deref sides1.digit_weights
  let d ← pins.Pin.digits st.pin.base
  let i ← registered.statement.Statement.slots st
  let tree1 ← registered.link.Tree.new st.pin i
  let s2 := alloc.vec.Vec.deref folds.ring
  let s3 := alloc.vec.Vec.deref folds.digest
  registered.link.check_leaves runRunnerInst run1 tree1 link1.leaves
    {
      ring := points.ring,
      ring_weights := s,
      digest := points.digest,
      digit_weights := s1,
      digit_bits := d.bits
    } link1.powers s2 s3 sides1.weights

/-- [aggregate_flat_verify_registered::registered::api::ends]:
    Source: 'aggregate/flat-verify/src/registered/api.rs' -/
def _root_.aggregate_flat_verify_registered.registered.api.ends
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (st : registered.statement.Statement) (points : primes.Rounds)
  (places : registered.rounds.Places) (sides1 : registered.rounds.Sides)
  (folds : registered.rounds.Folds) (link1 : registered.link.Link) (run1 : T0)
  :
  Result (core.result.Result (Unit × Unit) Refusal)
  := do
  let r ← registered.api.equations runRunnerInst places sides1 folds link1 run1
  let r1 ←
    registered.api.leaves runRunnerInst st points sides1 folds link1 run1
  run.paired r r1

/-- [aggregate_flat_verify_registered::registered::api::check]:
    Source: 'aggregate/flat-verify/src/registered/api.rs' -/
def _root_.aggregate_flat_verify_registered.registered.api.check
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (st : registered.statement.Statement) (proof : Slice Std.U64) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let v ← registered.statement.Statement.words st
  let s := alloc.vec.Vec.deref v
  let tr ← transcript.whole.Reader.keyed st.pin.base.byte s proof
  let (r, tr1) ← registered.api.first tr st.pin.base
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← primes.rounds tr1 st.pin.base
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ← registered.rounds.places tr2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, tr4) ← registered.opening.sample tr3 st.pin
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (r4, tr5) ← registered.rounds.folds tr4 st
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i ← registered.statement.Statement.slots st
            let tree1 ← registered.link.Tree.new st.pin i
            let s1 := alloc.vec.Vec.deref val4.ring
            let s2 := alloc.vec.Vec.deref val4.digest
            let (r5, tr6) ←
              registered.link.rounds runRunnerInst tr5 tree1
                st.pin.base.grind_roots s1 s2 run1
            let r6 ←
              registered.rounds.sides runRunnerInst st val1 val2 val4 run1
            let r7 ← run.paired r5 r6
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let (link1, sides1) := val5
              let r8 ←
                registered.api.rest runRunnerInst tr6 st val val3 link1 run1
              let r9 ←
                registered.api.ends runRunnerInst st val1 val2 sides1 val4
                  link1 run1
              let r10 ← run.paired r8 r9
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
              match cf6 with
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
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

/-- [aggregate_flat_verify_registered::registered::api::verify]:
    Source: 'aggregate/flat-verify/src/registered/api.rs' -/
def _root_.aggregate_flat_verify_registered.registered.api.verify
  {T0 : Type} (runRunnerInst : run.Runner T0) (id : Slice Std.U8)
  (header : Slice Std.U8) (message : Slice Std.U8) (object1 : Slice Std.U8)
  (run1 : T0) :
  Result (core.result.Result (alloc.vec.Vec Std.Usize) Refused)
  := do
  let r ← registered.header.Header.parse id header
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o ← registered.statement.public_words message
    match o with
    | none => ok (core.result.Result.Err Refused.Unsupported)
    | some «public» =>
      let r1 ← object.Object.parse_registered object1 val.keys
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue p =>
        let (pin, o1) := p
        let s := alloc.vec.Vec.deref o1.indices
        let r2 ← registered.header.Header.require_apart val s
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s1 := alloc.vec.Vec.deref o1.indices
          let r3 ←
            registered.statement.Statement.new pin val o1.bitmap s1 «public»
              o1.ct
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue s2 =>
            let r4 ← need (¬ o1.long) check.Check.ProofLong
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s3 := alloc.vec.Vec.deref o1.proof
              let r5 ←
                registered.api.check
                  (run.Checked.Insts.Aggregate_flat_verify_registeredRunRunner
                  runRunnerInst) s2 s3 run1
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok o1.indices)
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.Usize)
                  Refused.Insts.CoreConvertFromRefusal residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.Usize) Refused.Insts.CoreConvertFromRefusal
                residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.Usize) (core.convert.FromSame Refused)
              residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.Usize) (core.convert.FromSame Refused) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.Usize) (core.convert.FromSame Refused) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Std.Usize) (core.convert.FromSame Refused) residual

end aggregate_flat_verify_registered
