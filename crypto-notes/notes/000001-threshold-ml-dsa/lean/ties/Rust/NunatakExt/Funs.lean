-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakExt.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_ext

/-- [nunatak::ext::EK_LEN]
    Source: 'nunatak/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_ext.ext.EK_LEN : Std.Usize := 1568#usize

/-- [nunatak::ext::CT_LEN]
    Source: 'nunatak/src/ext.rs' -/
@[global_simps, irreducible] def _root_.nunatak_ext.ext.CT_LEN : Std.Usize := 1568#usize

end nunatak_ext
