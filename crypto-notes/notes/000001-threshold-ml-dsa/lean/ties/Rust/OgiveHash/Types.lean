-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.AllLive.Funs
import Rust.Rime.Funs
import Rust.Nunatak.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive_hash

/-- [ogive::frame::Framed]
    Source: 'ogive/src/frame.rs' -/
structure frame.Framed where
  sponge : mldsa.keccak.Xof

end ogive_hash
