-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.HashTypes
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::hash::Stream]
    Source: 'moulin/majority-full/src/hash.rs' -/
structure hash.Stream where
  sponge : hash.Sponge
  held : secret.Secret (alloc.vec.Vec Std.U8)
  «at» : Std.Usize

/-- [moulin_majority_full::hash::Span]
    Source: 'moulin/majority-full/src/hash.rs' -/
structure hash.Span where
  start : Std.Usize
  «end» : Std.Usize

end moulin_majority_full
