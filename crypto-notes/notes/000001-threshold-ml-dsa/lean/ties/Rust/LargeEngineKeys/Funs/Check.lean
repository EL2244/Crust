-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.LargeEngineKeys.Funs.CheckLayout
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::check::blocks]:
    Source: 'large-engine/src/check.rs' -/
def _root_.large_engine.check.blocks
  (plan : program.Plan) (ring : base.Ring) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let l ← check.layout.Layout.of plan ring
  ok l.blocks

end large_engine
