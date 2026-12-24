-- Written by code/translate.sh from the crate moulin-core. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_core_hash

/-- [moulin_core::secret::Secret]
    Source: 'moulin/core/src/secret.rs' -/
@[reducible]
def _root_.moulin_core_hash.secret.Secret (T : Type) := T

/-- [moulin_core::hash::Sponge]
    Source: 'moulin/core/src/hash.rs' -/
structure hash.Sponge where
  state : secret.Secret (alloc.vec.Vec Std.U64)
  rate : Std.Usize
  «at» : Std.Usize

/-- Trait declaration: [moulin_core::secret::Wipe]
    Source: 'moulin/core/src/secret.rs' -/
structure secret.Wipe (Self : Type) where
  wipe : Self → Result Self

/-- [moulin_core::hash::Stream]
    Source: 'moulin/core/src/hash.rs' -/
structure hash.Stream where
  sponge : hash.Sponge
  held : secret.Secret (alloc.vec.Vec Std.U8)
  «at» : Std.Usize

/-- [moulin_core::hash::Four]
    Source: 'moulin/core/src/hash.rs' -/
structure hash.Four where
  room : secret.Secret (alloc.vec.Vec Std.U64)
  start : Std.Usize
  «at» : Std.Usize

end moulin_core_hash
