-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Nunatak.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

/-- [nunatak::store::Loaded]
    Source: 'nunatak/src/store.rs' -/
@[reducible]
def _root_.nunatak.store.Loaded := keygen.Share

end nunatak
