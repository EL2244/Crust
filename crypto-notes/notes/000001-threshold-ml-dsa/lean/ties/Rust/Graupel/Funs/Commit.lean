-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::commit::COMMITMENT]
    Source: 'graupel/core/src/commit.rs' -/
@[global_simps, irreducible] def _root_.graupel.commit.COMMITMENT : Std.Usize := 64#usize

/-- [graupel::commit::OPENER]
    Source: 'graupel/core/src/commit.rs' -/
@[global_simps, irreducible] def _root_.graupel.commit.OPENER : Std.Usize := 48#usize

/-- [graupel::commit::check]:
    Source: 'graupel/core/src/commit.rs' -/
def _root_.graupel.commit.check
  (due : Array Std.U8 64#usize) (listed : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) due ()
  let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s listed
  if b
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err Abort.BadOpening)

end graupel
