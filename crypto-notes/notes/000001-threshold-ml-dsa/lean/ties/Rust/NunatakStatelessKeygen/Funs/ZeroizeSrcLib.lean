-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Rust.Std.Extra.OptionZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

variable [X : Outside]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for core::option::Option<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.nunatak_stateless.core.option.Option.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (Option Z) := {
  zeroize := core.option.Option.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

end nunatak_stateless
