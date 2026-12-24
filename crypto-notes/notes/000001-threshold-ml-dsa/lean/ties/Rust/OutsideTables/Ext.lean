-- Written by code/translate.sh from the crate outside-tables. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OutsideTables.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace outside_tables

/-- The calls that leave the translated code. -/
class Ext extends toFrazil : frazil.Ext where
  /-- outside_tables::ext::public_key -/
  ext_public_key : Array Std.U8 64#usize → Result (alloc.vec.Vec Std.U8)
  /-- outside_tables::ext::encapsulate -/
  outside_tables_ext_encapsulate : Slice Std.U8 → Array Std.U8 32#usize → Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8 32#usize))))
  /-- outside_tables::ext::decapsulate -/
  outside_tables_ext_decapsulate : Array Std.U8 64#usize → Slice Std.U8 → Result (Option (zeroize.Zeroizing (Array Std.U8 32#usize)))

variable [X : Ext]

def _root_.outside_tables.ext.public_key := @X.ext_public_key

def _root_.outside_tables.ext.encapsulate := @X.outside_tables_ext_encapsulate

def _root_.outside_tables.ext.decapsulate := @X.outside_tables_ext_decapsulate

end outside_tables
