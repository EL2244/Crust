-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Graupel.Types
import Rust.Graupel.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

variable [X : Ext]

/-- [graupel::hash::width]:
    Source: 'graupel/core/src/hash.rs' -/
def _root_.graupel.hash.width (modulus : Std.U64) : Result Std.U32 := do
  let i ← modulus - 1#u64
  let i1 ← lift (core.num.U64.leading_zeros i)
  core.num.U64.BITS - i1

/-- [graupel::hash::label::PAD_W]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel.hash.label.PAD_W : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 112#u8,
      97#u8, 100#u8, 45#u8, 119#u8
      ])

/-- [graupel::hash::label::PAD_V]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel.hash.label.PAD_V : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 112#u8,
      97#u8, 100#u8, 45#u8, 118#u8
      ])

/-- [graupel::hash::label::PAD_LOCK]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel.hash.label.PAD_LOCK : Slice Std.U8 :=
  Array.to_slice
    (Array.make 16#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 112#u8,
      97#u8, 100#u8, 45#u8, 108#u8, 111#u8, 99#u8, 107#u8
      ])

/-- [graupel::hash::label::PAD_Z]
    Source: 'graupel/core/src/hash.rs' -/
@[global_simps, irreducible]
def _root_.graupel.hash.label.PAD_Z : Slice Std.U8 :=
  Array.to_slice
    (Array.make 13#usize [
      103#u8, 114#u8, 97#u8, 117#u8, 112#u8, 101#u8, 108#u8, 47#u8, 112#u8,
      97#u8, 100#u8, 45#u8, 122#u8
      ])

end graupel
