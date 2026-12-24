-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesMember.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::member::of]:
    Source: 'glaze/lasting-samples/src/member.rs' -/
def _root_.glaze_lasting_samples.member.of
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key) :
  Result (core.result.Result glaze_lasting.member.Member
    glaze_lasting.error.Abort)
  := do
  let b ← glaze_joined.keys.Key.serves key group
  let b1 : Bool ←
    if b
    then
      do
      let gp ←
        glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
      glaze_joined.form.Form.Insts.CoreCmpPartialEqForm.eq gp.row.form
        glaze_joined.form.Form.PLAIN
    else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let gp ←
      glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
    let kp2 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let s := alloc.vec.Vec.deref kp2.pairs
    glaze_lasting.member.Member.tested kp.group kp1.id gp.row.core.t s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      glaze_lasting.member.Member (core.convert.FromSame
      glaze_lasting.error.Abort) residual

end glaze_lasting_samples
