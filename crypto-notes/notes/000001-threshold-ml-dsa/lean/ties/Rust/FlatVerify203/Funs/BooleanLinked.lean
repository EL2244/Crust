-- Written by code/translate.sh from the crate aggregate-flat-verify-203. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerify203.Types
import Rust.FlatVerify203.Funs.Boolean
import Rust.FlatVerify203.Funs.BooleanFixed
import Rust.FlatVerify203.Funs.BooleanPlain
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

/-- [aggregate_flat_verify_203::boolean::linked::GRIND_MU]
    Source: 'aggregate/flat-verify/src/boolean/linked.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_203.boolean.linked.GRIND_MU : Std.U32 := 0#u32

/-- [aggregate_flat_verify_203::boolean::linked::verify]:
    Source: 'aggregate/flat-verify/src/boolean/linked.rs' -/
def _root_.aggregate_flat_verify_203.boolean.linked.verify
  (tr : transcript.whole.Reader) (st : statement.held.Statement)
  (link1 : link.BitClaim) (sample : Option claims.Sample) :
  Result ((core.result.Result claims.Claim Refusal) × transcript.whole.Reader)
  := do
  let (r, tr1) ←
    transcript.whole.Reader.grind_subfield tr boolean.linked.GRIND_MU
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (slot, tr2) ← transcript.whole.Reader.draw_es tr1 st.pin.n
    let (word, tr3) ←
      transcript.whole.Reader.draw_es tr2 boolean.fixed.MU_LOG_WORDS
    let s := alloc.vec.Vec.deref slot
    let s1 := alloc.vec.Vec.deref word
    let value ← boolean.plain.mu_value st.mu s s1
    let i ← statement.held.Statement.count st
    boolean.half tr3 st.pin.n i link1 (some { slot, word, value }) sample none
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        claims.Claim (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

end aggregate_flat_verify_203
