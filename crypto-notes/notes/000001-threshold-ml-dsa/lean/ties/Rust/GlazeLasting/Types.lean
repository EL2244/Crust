-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.GlazeProof.Funs
import Rust.Glaze.Funs
import Rust.MoulinUnaided.Funs
import Rust.GlazeJoined.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

/-- [glaze_lasting::check::Claim]
    Source: 'glaze/lasting/src/check.rs' -/
structure check.Claim where
  terms : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)
  value : moulin_core.field.Fp

/-- [glaze_lasting::error::Abort]
    Source: 'glaze/lasting/src/error.rs' -/
@[discriminant isize]
inductive error.Abort where
| Engine : moulin_mpc.error.Abort → error.Abort
| Task : error.Abort
| Form : error.Abort
| State : error.Abort
| Bytes : error.Abort
| Tag : error.Abort
| Opening : error.Abort
| Marked : error.Abort
| Unwritten : error.Abort
| Column : error.Abort
| Matrix : error.Abort
| OwnProjection : error.Abort
| Projection : error.Abort
| Early : error.Abort
| Square : error.Abort
| LaneBound : error.Abort
| LaneClass : error.Abort
| Transfer : error.Abort
| Tie : error.Abort
| Proof : error.Abort
| Nobody : error.Abort
| Faulty : error.Abort

/-- [glaze_lasting::params::Chain]
    Source: 'glaze/lasting/src/params.rs' -/
structure params.Chain where
  draws : Std.Usize
  extra : moulin_mpc.ring.int192.I192

/-- [glaze_lasting::params::Form]
    Source: 'glaze/lasting/src/params.rs' -/
structure params.Form where
  number : Std.U8
  rank : Std.Usize
  digit : Std.Usize

/-- [glaze_lasting::session::Plan]
    Source: 'glaze/lasting/src/session.rs' -/
structure session.Plan where
  opened : alloc.vec.Vec Bool
  groups : Std.Usize
  lanes : Std.Usize

/-- [glaze_lasting::zq::four::Four]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Four := Array (Array Std.U32 4#usize) 5#usize

/-- [glaze_lasting::zq::four::Sums]
    Source: 'glaze/lasting/src/zq/four.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.four.Sums := Array (Array Std.U64 4#usize) 9#usize

/-- [glaze_lasting::zq::Zq]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Zq := Array Std.U64 3#usize

/-- [glaze_lasting::zq::Sum]
    Source: 'glaze/lasting/src/zq.rs' -/
@[reducible]
def _root_.glaze_lasting.zq.Sum := Array Std.U64 6#usize

end glaze_lasting
