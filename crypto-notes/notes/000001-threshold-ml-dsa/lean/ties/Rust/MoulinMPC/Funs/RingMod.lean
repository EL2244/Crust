-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::ring::ESCROW]
    Source: 'moulin/mpc/src/ring/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.ring.ESCROW : Std.Usize := 1024#usize

/-- [moulin_mpc::ring::N]
    Source: 'moulin/mpc/src/ring/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.ring.N : Std.Usize := 16384#usize

/-- [moulin_mpc::ring::BASE]
    Source: 'moulin/mpc/src/ring/mod.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.ring.BASE : Std.Usize := 128#usize

end moulin_mpc
