-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::register::matrix::WIDTH]
    Source: 'aggregate/verify/src/register/matrix.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.register.matrix.WIDTH : Std.Usize := 2#usize

/-- [aggregate_verify::register::matrix::RANK]
    Source: 'aggregate/verify/src/register/matrix.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.register.matrix.RANK : Std.Usize := 16#usize

end aggregate_verify
