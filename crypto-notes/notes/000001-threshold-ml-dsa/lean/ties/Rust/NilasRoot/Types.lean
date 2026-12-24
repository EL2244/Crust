-- Written by code/translate.sh from the crate nilas-root. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Nilas.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nilas_root

/-- [nilas_root::Policy]
    Source: 'nilas-root/src/lib.rs' -/
structure Policy where
  longest : Std.U64
  skew : Std.U64
  suffix : alloc.vec.Vec Std.U8

/-- [nilas_root::Approver]
    Source: 'nilas-root/src/lib.rs' -/
structure Approver where
  list : nilas.list.List
  policy : Policy

/-- [nilas_root::x509::Anchor]
    Source: 'nilas-root/src/x509.rs' -/
structure x509.Anchor where
  set : mldsa.params.Set
  key : alloc.vec.Vec Std.U8
  «name» : alloc.vec.Vec Std.U8
  digest : alloc.vec.Vec Std.U8

end nilas_root
