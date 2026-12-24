-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::secret::Secret]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full.secret.Secret (T : Type) := T

/-- Trait declaration: [moulin_majority_full::secret::Wipe]
    Source: 'moulin/majority-full/src/secret.rs' -/
structure secret.Wipe (Self : Type) where
  wipe : Self → Result Self

end moulin_majority_full
