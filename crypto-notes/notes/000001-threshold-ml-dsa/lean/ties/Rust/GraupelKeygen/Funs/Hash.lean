-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::hash::label::POINT]
    Source: 'graupel/keygen/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.hash.label.POINT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 20#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 107#u8,
      101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8, 112#u8, 111#u8, 105#u8,
      110#u8, 116#u8
      ])

/-- [graupel_keygen::hash::label::ENCRYPT]
    Source: 'graupel/keygen/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.hash.label.ENCRYPT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 22#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 107#u8,
      101#u8, 121#u8, 103#u8, 101#u8, 110#u8, 47#u8, 101#u8, 110#u8, 99#u8,
      114#u8, 121#u8, 112#u8, 116#u8
      ])

/-- [graupel_keygen::hash::label::LATE]
    Source: 'graupel/keygen/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.hash.label.LATE : Str := Rust.toStr "graupel/keygen/late"

end graupel_keygen
