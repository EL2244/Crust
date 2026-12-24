-- Written by code/translate.sh from the crate glaze-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoHelpedDealtCalls.Types
import Rust.PingoHelpedDealtCalls.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_helped

variable [X : Dealing]

/-- [glaze_helped::key::dealt::steering]:
    Source: 'glaze/helped/src/key/dealt.rs' -/
def _root_.glaze_helped.key.dealt.steering (g : key.Group) : Result glaze.steer.Table := do
  let i ← pingo.params.Q - 1#i64
  let r ← rows.Plan.impl.row g.plan
  let i1 ← i >>> r.cell
  glaze.steer.Table.new g.public g.d.row.dev2 i1

/-- [glaze_helped::key::dealt::{glaze_helped::key::dealt::Key}::party]:
    Source: 'glaze/helped/src/key/dealt.rs' -/
def _root_.glaze_helped.key.dealt.Key.party (self : key.dealt.Key) : Result Std.Usize := do
  ok self.groups.me

end glaze_helped
