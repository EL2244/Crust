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

/-- [moulin_majority_full::packed::sizes::PackedSizes]
    Source: 'moulin/majority-full/src/packed/sizes.rs' -/
structure packed.sizes.PackedSizes where
  c : Std.Usize
  groups : Std.Usize
  polynomials : Std.Usize
  cx : Std.Usize
  signs : Std.Usize
  masks : Std.Usize
  products : Std.Usize

end moulin_majority_full
