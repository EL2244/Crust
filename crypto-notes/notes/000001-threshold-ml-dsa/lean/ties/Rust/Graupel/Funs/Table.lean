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

/-- [graupel::table::ZERO_ROWS]
    Source: 'graupel/core/src/table.rs' -/
@[global_simps, irreducible] def _root_.graupel.table.ZERO_ROWS : Std.Usize := 3#usize

/-- [graupel::table::{graupel::table::Table<E>}::hash]:
    Source: 'graupel/core/src/table.rs' -/
def _root_.graupel.table.Table.impl.hash
  {E : Type} (self : table.Table E) : Result (Array Std.U8 64#usize) := do
  ok self.hash

/-- [graupel::table::{graupel::table::Table<E>}::ring]:
    Source: 'graupel/core/src/table.rs' -/
def _root_.graupel.table.Table.impl.ring
  {E : Type} (self : table.Table E) : Result graupel_fhe.opening.Ring := do
  ok self.ring

/-- [graupel::table::{graupel::table::Table<E>}::zero_rows]:
    Source: 'graupel/core/src/table.rs' -/
def _root_.graupel.table.Table.impl.zero_rows
  {E : Type} (self : table.Table E) :
  Result (Array graupel_fhe.opening.Ciphertext 3#usize)
  := do
  ok self.zero_rows

end graupel
