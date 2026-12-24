-- Written by code/translate.sh from the crate aggregate-flat-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify.Types
import Rust.FlatVerify.Funs.Link
import Rust.FlatVerify.Funs.LinkHeld
import Rust.FlatVerify.Funs.PrimesHeld
import Rust.FlatVerify.Funs.Run
import Rust.FlatVerify.Funs.StatementHeld
import Rust.FlatVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify

variable [X : aggregate_flat_verify.Ext]

/-- [aggregate_flat_verify::held::linked]:
    Source: 'aggregate/flat-verify/src/held.rs' -/
def _root_.aggregate_flat_verify.held.linked
  {T0 : Type} (runRunnerInst : run.Runner T0) (tr : transcript.subfield.Reader)
  (st : statement.held.Statement) (points : primes.Rounds) (run1 : T0) :
  Result ((core.result.Result (link.held.Link × primes.held.Sides) Refusal) ×
    transcript.subfield.Reader)
  := do
  let i ← statement.held.Statement.slots st
  let shape ← link.Shape.new st.pin i
  let (r, tr1) ←
    link.held.rounds runRunnerInst tr shape st.pin.grind_roots points.ring
      points.digest run1
  let r1 ← primes.held.sides runRunnerInst st points run1
  let r2 ← run.paired r r1
  ok (r2, tr1)

/-- [aggregate_flat_verify::held::leaves]:
    Source: 'aggregate/flat-verify/src/held.rs' -/
def _root_.aggregate_flat_verify.held.leaves
  {T0 : Type} (runRunnerInst : run.Runner T0) (st : statement.held.Statement)
  (points : primes.Rounds) (link1 : link.held.Link)
  (sides1 : primes.held.Sides) (run1 : T0) :
  Result (core.result.Result Unit Refusal)
  := do
  let r ← primes.held.Sides.require sides1 link1.ring_rows link1.digest_rows
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← statement.held.Statement.slots st
    let shape ← link.Shape.new st.pin i
    let s := alloc.vec.Vec.deref sides1.ring_weights
    let s1 := alloc.vec.Vec.deref sides1.digit_weights
    link.held.check_leaves runRunnerInst run1 st.pin.form shape link1.leaves
      points.ring s points.digest s1
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame Refusal) residual

end aggregate_flat_verify
