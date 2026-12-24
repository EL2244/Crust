-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinCore.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core

variable [X : Ext]

/-- [moulin_core::labels::DRAW]
    Source: 'moulin/core/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.labels.DRAW : Str := Rust.toStr "core/draw"

/-- [moulin_core::labels::PREFIX]
    Source: 'moulin/core/src/labels.rs' -/
@[global_simps, irreducible]
def _root_.moulin_core.labels.PREFIX : Slice Std.U8 :=
  Array.to_slice
    (Array.make 7#usize [
      109#u8, 111#u8, 117#u8, 108#u8, 105#u8, 110#u8, 45#u8
      ])

/-- [moulin_core::labels::SEED]
    Source: 'moulin/core/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_core.labels.SEED : Str := Rust.toStr "core/seed"

end moulin_core
