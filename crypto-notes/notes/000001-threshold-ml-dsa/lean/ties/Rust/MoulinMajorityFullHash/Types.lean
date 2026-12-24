-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full_hash

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::secret::Secret]
    Source: 'moulin/majority-full/src/secret.rs' -/
@[reducible]
def _root_.moulin_majority_full_hash.secret.Secret (T : Type) := T

/-- [moulin_majority_full::hash::Sponge]
    Source: 'moulin/majority-full/src/hash.rs' -/
structure hash.Sponge where
  state : secret.Secret (alloc.vec.Vec Std.U64)
  rate : Std.Usize
  «at» : Std.Usize

/-- Trait declaration: [moulin_majority_full::secret::Wipe]
    Source: 'moulin/majority-full/src/secret.rs' -/
structure secret.Wipe (Self : Type) where
  wipe : Self → Result Self

/-- [moulin_majority_full::hash::Stream]
    Source: 'moulin/majority-full/src/hash.rs' -/
structure hash.Stream where
  sponge : hash.Sponge
  held : secret.Secret (alloc.vec.Vec Std.U8)
  «at» : Std.Usize

/-- [moulin_majority_full::hash::Four]
    Source: 'moulin/majority-full/src/hash.rs' -/
structure hash.Four where
  room : secret.Secret (alloc.vec.Vec Std.U64)
  start : Std.Usize
  «at» : Std.Usize

end moulin_majority_full_hash
