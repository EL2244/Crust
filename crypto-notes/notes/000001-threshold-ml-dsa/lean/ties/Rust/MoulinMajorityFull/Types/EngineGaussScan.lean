-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.HashTypes
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::engine::gauss::scan::Table]
    Source: 'moulin/majority-full/src/engine/gauss/scan.rs' -/
@[reducible]
def _root_.moulin_majority_full.engine.gauss.scan.Table :=
  alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 2#usize))

/-- [moulin_majority_full::engine::gauss::scan::Room]
    Source: 'moulin/majority-full/src/engine/gauss/scan.rs' -/
structure engine.gauss.scan.Room where
  bits : secret.Secret (Array Std.U64 512#usize)
  below : secret.Secret (Array Std.U64 2176#usize)

/-- [moulin_majority_full::engine::gauss::scan::Scan]
    Source: 'moulin/majority-full/src/engine/gauss/scan.rs' -/
structure engine.gauss.scan.Scan where
  streams : hash.Four
  room : engine.gauss.scan.Room
  «at» : Std.Usize

end moulin_majority_full
