-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- [nunatak_stateless::ext::EK_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.ext.EK_LEN : Std.Usize := 1568#usize

/-- [nunatak_stateless::ext::CT_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.ext.CT_LEN : Std.Usize := 1568#usize

/-- [nunatak_stateless::ext::ID_PK_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.ext.ID_PK_LEN : Std.Usize := 1952#usize

/-- [nunatak_stateless::ext::ID_SIG_LEN]
    Source: 'nunatak-stateless/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_stateless.ext.ID_SIG_LEN : Std.Usize := 3309#usize

end nunatak_stateless
