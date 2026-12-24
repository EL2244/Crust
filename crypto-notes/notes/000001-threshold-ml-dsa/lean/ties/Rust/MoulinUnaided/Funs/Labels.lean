-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::labels::HOLDS]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.HOLDS : Str := Rust.toStr "u/holds"

/-- [moulin_unaided::labels::NONCE_PAD]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.NONCE_PAD : Str := Rust.toStr "u/nonce-pad"

/-- [moulin_unaided::labels::LAGRANGE]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.LAGRANGE : Str := Rust.toStr "u/lagrange"

/-- [moulin_unaided::labels::SHARE]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.SHARE : Str := Rust.toStr "u/share"

/-- [moulin_unaided::labels::LOAD]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.LOAD : Str := Rust.toStr "u/load"

/-- [moulin_unaided::labels::COMMITTEE]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.COMMITTEE : Str := Rust.toStr "u/committee"

/-- [moulin_unaided::labels::NAME]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.labels.NAME : Array Std.U8 8#usize :=
  Array.make 8#usize [
    109#u8, 111#u8, 117#u8, 108#u8, 105#u8, 110#u8, 45#u8, 117#u8
    ]

/-- [moulin_unaided::labels::IDENTITY]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.IDENTITY : Str := Rust.toStr "u/identity"

/-- [moulin_unaided::labels::STORED]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.STORED : Str := Rust.toStr "u/stored"

/-- [moulin_unaided::labels::ONLINE]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.ONLINE : Str := Rust.toStr "u/online"

/-- [moulin_unaided::labels::PICK]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.PICK : Str := Rust.toStr "u/pick"

/-- [moulin_unaided::labels::VECTORS]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.VECTORS : Str := Rust.toStr "u/vectors"

/-- [moulin_unaided::labels::WEIGHTS]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.WEIGHTS : Str := Rust.toStr "u/weights"

/-- [moulin_unaided::labels::CONVERT]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.CONVERT : Str := Rust.toStr "u/weights"

/-- [moulin_unaided::labels::PAIR]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.PAIR : Str := Rust.toStr "u/pair"

/-- [moulin_unaided::labels::IMAGE]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.IMAGE : Str := Rust.toStr "u/image"

/-- [moulin_unaided::labels::KEY]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.KEY : Str := Rust.toStr "u/key"

/-- [moulin_unaided::labels::MARK]
    Source: 'moulin/unaided/src/labels.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.labels.MARK : Str := Rust.toStr "u/mark"

end moulin_unaided
