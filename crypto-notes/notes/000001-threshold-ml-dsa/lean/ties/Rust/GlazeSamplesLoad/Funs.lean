-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesLoad.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::store::load]:
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.load
  (member1 : glaze_lasting.member.Member) (store1 : Slice Std.U8)
  (marks : Slice Std.U8) :
  Result (core.result.Result (store.Loaded × store.Write)
    glaze_lasting.error.Abort)
  := do
  let r ← store.Loaded.impl.load member1 store1 marks
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ← lift (Array.to_slice (Std.Array.empty Std.Usize))
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U64))
    let (write, val1) ← store.Loaded.mark val s s1
    ok (core.result.Result.Ok (val1, write))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (store.Loaded × store.Write) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

end glaze_lasting_samples
