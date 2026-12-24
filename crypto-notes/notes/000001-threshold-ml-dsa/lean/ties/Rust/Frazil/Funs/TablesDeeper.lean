-- Written by code/translate.sh from the crate frazil. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Frazil.Types
import Rust.Frazil.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil

variable [X : Ext]

/-- [frazil::tables::deeper::part]:
    Source: 'frazil/src/tables/deeper.rs' -/
def _root_.frazil.tables.deeper.part
  (own : Slice Std.U8) (halves : Slice Std.U8) (deep : Slice Std.U8)
  (bits : Std.Usize) (cells : Slice (Std.U64 × Std.U8)) :
  Result tables.levers.Deeper
  := do
  let v ← alloc.slice.Slice.to_vec (BuiltinClone (Std.U64 × Std.U8)) cells
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 own
  let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 halves
  let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 deep
  ok { own := v1, halves := v2, deep := v3, cells := { bits, cells := v } }

/-- [frazil::tables::deeper::WHOLE_OWN_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_OWN_1 : Array Std.U8 68#usize :=
  Array.make 68#usize [
    2#u8, 1#u8, 1#u8, 1#u8, 3#u8, 2#u8, 0#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8,
    4#u8, 3#u8, 1#u8, 0#u8, 4#u8, 3#u8, 2#u8, 1#u8, 5#u8, 3#u8, 2#u8, 1#u8,
    1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8, 5#u8, 4#u8, 3#u8,
    4#u8, 2#u8, 1#u8, 1#u8, 4#u8, 1#u8, 1#u8, 0#u8, 7#u8, 6#u8, 5#u8, 2#u8,
    4#u8, 3#u8, 1#u8, 0#u8, 7#u8, 6#u8, 3#u8, 2#u8, 7#u8, 5#u8, 2#u8, 0#u8,
    8#u8, 5#u8, 3#u8, 1#u8, 5#u8, 4#u8, 2#u8, 1#u8
    ]

/-- [frazil::tables::deeper::WHOLE_HALVES_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_HALVES_1 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    2#u8, 3#u8, 2#u8, 4#u8, 4#u8, 5#u8, 1#u8, 0#u8, 6#u8, 4#u8, 4#u8, 5#u8,
    4#u8, 7#u8, 6#u8, 6#u8, 5#u8
    ]

/-- [frazil::tables::deeper::WHOLE_DEEP_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_DEEP_1 : Array Std.U8 288#usize :=
  Array.make 288#usize [
    4#u8, 4#u8, 4#u8, 6#u8, 6#u8, 6#u8, 8#u8, 8#u8, 0#u8, 2#u8, 2#u8, 3#u8,
    3#u8, 3#u8, 4#u8, 6#u8, 0#u8, 2#u8, 2#u8, 5#u8, 5#u8, 7#u8, 7#u8, 8#u8,
    1#u8, 1#u8, 5#u8, 5#u8, 7#u8, 7#u8, 9#u8, 9#u8, 0#u8, 3#u8, 5#u8, 5#u8,
    6#u8, 6#u8, 6#u8, 6#u8, 0#u8, 1#u8, 1#u8, 2#u8, 2#u8, 7#u8, 7#u8, 8#u8,
    0#u8, 1#u8, 1#u8, 2#u8, 2#u8, 5#u8, 5#u8, 6#u8, 0#u8, 1#u8, 1#u8, 3#u8,
    3#u8, 7#u8, 7#u8, 8#u8, 2#u8, 5#u8, 5#u8, 5#u8, 6#u8, 8#u8, 9#u8, 9#u8,
    2#u8, 3#u8, 7#u8, 7#u8, 7#u8, 8#u8, 10#u8, 10#u8, 1#u8, 1#u8, 3#u8, 4#u8,
    9#u8, 9#u8, 10#u8, 10#u8, 1#u8, 1#u8, 3#u8, 5#u8, 7#u8, 8#u8, 10#u8, 10#u8,
    0#u8, 1#u8, 1#u8, 2#u8, 4#u8, 8#u8, 10#u8, 10#u8, 3#u8, 3#u8, 3#u8, 5#u8,
    5#u8, 5#u8, 7#u8, 8#u8, 0#u8, 1#u8, 1#u8, 4#u8, 6#u8, 7#u8, 11#u8, 11#u8,
    1#u8, 1#u8, 2#u8, 3#u8, 7#u8, 8#u8, 9#u8, 9#u8, 0#u8, 2#u8, 3#u8, 4#u8,
    9#u8, 9#u8, 10#u8, 10#u8, 0#u8, 5#u8, 5#u8, 5#u8, 10#u8, 10#u8, 11#u8,
    11#u8, 0#u8, 1#u8, 1#u8, 2#u8, 4#u8, 7#u8, 7#u8, 8#u8, 2#u8, 6#u8, 7#u8,
    7#u8, 8#u8, 9#u8, 11#u8, 11#u8, 0#u8, 2#u8, 3#u8, 5#u8, 11#u8, 11#u8,
    12#u8, 12#u8, 0#u8, 1#u8, 1#u8, 4#u8, 7#u8, 7#u8, 10#u8, 10#u8, 0#u8, 5#u8,
    5#u8, 8#u8, 10#u8, 10#u8, 11#u8, 11#u8, 2#u8, 3#u8, 3#u8, 3#u8, 5#u8, 6#u8,
    7#u8, 8#u8, 0#u8, 2#u8, 9#u8, 9#u8, 10#u8, 10#u8, 11#u8, 11#u8, 3#u8, 3#u8,
    3#u8, 8#u8, 10#u8, 10#u8, 11#u8, 11#u8, 1#u8, 8#u8, 9#u8, 9#u8, 10#u8,
    10#u8, 11#u8, 12#u8, 0#u8, 2#u8, 4#u8, 5#u8, 6#u8, 8#u8, 13#u8, 13#u8,
    1#u8, 2#u8, 4#u8, 7#u8, 7#u8, 7#u8, 8#u8, 9#u8, 0#u8, 1#u8, 4#u8, 7#u8,
    10#u8, 10#u8, 11#u8, 12#u8, 1#u8, 2#u8, 3#u8, 6#u8, 7#u8, 10#u8, 13#u8,
    13#u8, 2#u8, 4#u8, 6#u8, 8#u8, 12#u8, 12#u8, 13#u8, 13#u8, 3#u8, 3#u8,
    6#u8, 7#u8, 11#u8, 11#u8, 12#u8, 12#u8, 0#u8, 1#u8, 1#u8, 6#u8, 10#u8,
    10#u8, 12#u8, 12#u8, 0#u8, 1#u8, 2#u8, 3#u8, 3#u8, 5#u8, 5#u8, 5#u8, 7#u8,
    7#u8, 8#u8, 8#u8, 8#u8, 12#u8, 12#u8, 14#u8
    ]

/-- [frazil::tables::deeper::WHOLE_CELLS_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_CELLS_1 : Array (Std.U64 × Std.U8) 16#usize :=
  Array.make 16#usize [
    (0#u64, 0#u8), (1397942151575892#u64, 0#u8), (312797002640738#u64, 1#u8),
    (1004568488730138#u64, 2#u8), (876439638712552#u64, 0#u8),
    (162125031303299#u64, 0#u8), (20611884681374#u64, 0#u8),
    (1801046411510#u64, 1#u8), (108161244107#u64, 1#u8), (4464347712#u64,
    1#u8), (126643796#u64, 1#u8), (2469160#u64, 1#u8), (33086#u64, 2#u8),
    (304#u64, 2#u8), (1#u64, 2#u8), (0#u64, 3#u8)
    ]

/-- [frazil::tables::deeper::WHOLE_OWN_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_OWN_2 : Array Std.U8 136#usize :=
  Array.make 136#usize [
    4#u8, 3#u8, 3#u8, 2#u8, 2#u8, 2#u8, 1#u8, 1#u8, 5#u8, 4#u8, 3#u8, 2#u8,
    1#u8, 1#u8, 1#u8, 1#u8, 6#u8, 5#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    7#u8, 6#u8, 5#u8, 4#u8, 1#u8, 0#u8, 0#u8, 0#u8, 8#u8, 7#u8, 6#u8, 5#u8,
    3#u8, 1#u8, 0#u8, 0#u8, 6#u8, 4#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    9#u8, 8#u8, 7#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 10#u8, 9#u8, 7#u8, 5#u8,
    3#u8, 2#u8, 0#u8, 0#u8, 9#u8, 8#u8, 6#u8, 4#u8, 2#u8, 1#u8, 0#u8, 0#u8,
    11#u8, 6#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8, 6#u8, 3#u8, 2#u8,
    1#u8, 0#u8, 0#u8, 0#u8, 12#u8, 10#u8, 8#u8, 5#u8, 1#u8, 0#u8, 0#u8, 0#u8,
    11#u8, 10#u8, 9#u8, 5#u8, 4#u8, 3#u8, 2#u8, 1#u8, 11#u8, 10#u8, 8#u8, 7#u8,
    6#u8, 3#u8, 2#u8, 0#u8, 13#u8, 12#u8, 3#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8,
    13#u8, 10#u8, 7#u8, 5#u8, 2#u8, 0#u8, 0#u8, 0#u8, 13#u8, 14#u8, 13#u8,
    11#u8, 10#u8, 8#u8, 4#u8, 2#u8
    ]

/-- [frazil::tables::deeper::WHOLE_HALVES_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_HALVES_2 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 6#u8, 9#u8, 10#u8, 9#u8, 11#u8, 9#u8, 12#u8,
    11#u8, 11#u8, 13#u8, 13#u8, 12#u8
    ]

/-- [frazil::tables::deeper::WHOLE_DEEP_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_DEEP_2 : Array Std.U8 768#usize :=
  Array.make 768#usize [
    0#u8, 2#u8, 3#u8, 3#u8, 4#u8, 4#u8, 5#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8,
    8#u8, 8#u8, 11#u8, 11#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8, 1#u8, 2#u8, 2#u8,
    4#u8, 4#u8, 6#u8, 6#u8, 9#u8, 9#u8, 14#u8, 14#u8, 0#u8, 0#u8, 4#u8, 4#u8,
    7#u8, 7#u8, 8#u8, 8#u8, 11#u8, 11#u8, 13#u8, 13#u8, 14#u8, 14#u8, 15#u8,
    15#u8, 1#u8, 1#u8, 2#u8, 2#u8, 5#u8, 5#u8, 6#u8, 6#u8, 8#u8, 8#u8, 9#u8,
    9#u8, 11#u8, 11#u8, 15#u8, 15#u8, 0#u8, 0#u8, 1#u8, 1#u8, 4#u8, 4#u8, 6#u8,
    6#u8, 8#u8, 8#u8, 14#u8, 14#u8, 15#u8, 15#u8, 16#u8, 16#u8, 0#u8, 2#u8,
    2#u8, 3#u8, 3#u8, 4#u8, 5#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8, 10#u8, 10#u8,
    13#u8, 13#u8, 4#u8, 4#u8, 4#u8, 4#u8, 5#u8, 5#u8, 7#u8, 7#u8, 10#u8, 10#u8,
    13#u8, 13#u8, 14#u8, 14#u8, 15#u8, 15#u8, 3#u8, 3#u8, 4#u8, 4#u8, 4#u8,
    4#u8, 5#u8, 5#u8, 8#u8, 8#u8, 12#u8, 12#u8, 15#u8, 15#u8, 17#u8, 17#u8,
    2#u8, 2#u8, 3#u8, 3#u8, 5#u8, 5#u8, 6#u8, 6#u8, 8#u8, 8#u8, 9#u8, 9#u8,
    13#u8, 13#u8, 16#u8, 16#u8, 4#u8, 4#u8, 4#u8, 4#u8, 5#u8, 5#u8, 8#u8, 8#u8,
    9#u8, 9#u8, 11#u8, 11#u8, 13#u8, 13#u8, 14#u8, 14#u8, 2#u8, 3#u8, 3#u8,
    4#u8, 5#u8, 6#u8, 8#u8, 8#u8, 9#u8, 9#u8, 10#u8, 10#u8, 11#u8, 11#u8,
    15#u8, 15#u8, 0#u8, 1#u8, 3#u8, 6#u8, 8#u8, 12#u8, 12#u8, 13#u8, 13#u8,
    14#u8, 14#u8, 14#u8, 17#u8, 17#u8, 18#u8, 18#u8, 3#u8, 4#u8, 5#u8, 7#u8,
    9#u8, 9#u8, 10#u8, 10#u8, 11#u8, 12#u8, 12#u8, 13#u8, 15#u8, 16#u8, 18#u8,
    18#u8, 1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 10#u8, 10#u8, 11#u8,
    12#u8, 12#u8, 17#u8, 17#u8, 18#u8, 18#u8, 1#u8, 2#u8, 3#u8, 9#u8, 9#u8,
    10#u8, 10#u8, 13#u8, 13#u8, 14#u8, 15#u8, 15#u8, 18#u8, 18#u8, 19#u8,
    19#u8, 4#u8, 5#u8, 6#u8, 8#u8, 12#u8, 12#u8, 13#u8, 13#u8, 16#u8, 16#u8,
    17#u8, 17#u8, 18#u8, 18#u8, 19#u8, 19#u8, 0#u8, 1#u8, 1#u8, 2#u8, 4#u8,
    5#u8, 6#u8, 7#u8, 8#u8, 11#u8, 13#u8, 13#u8, 15#u8, 15#u8, 16#u8, 16#u8,
    1#u8, 1#u8, 4#u8, 5#u8, 6#u8, 9#u8, 9#u8, 11#u8, 14#u8, 14#u8, 15#u8,
    15#u8, 17#u8, 17#u8, 20#u8, 20#u8, 0#u8, 1#u8, 3#u8, 4#u8, 9#u8, 9#u8,
    9#u8, 12#u8, 12#u8, 13#u8, 13#u8, 14#u8, 14#u8, 14#u8, 15#u8, 15#u8, 1#u8,
    2#u8, 3#u8, 4#u8, 8#u8, 10#u8, 10#u8, 11#u8, 12#u8, 12#u8, 17#u8, 17#u8,
    18#u8, 18#u8, 19#u8, 19#u8, 1#u8, 5#u8, 7#u8, 8#u8, 9#u8, 10#u8, 10#u8,
    10#u8, 12#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 18#u8, 0#u8, 1#u8,
    2#u8, 3#u8, 4#u8, 8#u8, 9#u8, 13#u8, 14#u8, 15#u8, 19#u8, 19#u8, 20#u8,
    20#u8, 21#u8, 21#u8, 0#u8, 1#u8, 4#u8, 5#u8, 8#u8, 10#u8, 10#u8, 11#u8,
    12#u8, 12#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 4#u8, 5#u8, 6#u8,
    8#u8, 9#u8, 9#u8, 10#u8, 10#u8, 12#u8, 12#u8, 13#u8, 13#u8, 15#u8, 15#u8,
    21#u8, 21#u8, 0#u8, 1#u8, 1#u8, 3#u8, 4#u8, 9#u8, 9#u8, 9#u8, 13#u8, 15#u8,
    15#u8, 15#u8, 19#u8, 19#u8, 20#u8, 20#u8, 0#u8, 7#u8, 10#u8, 10#u8, 12#u8,
    12#u8, 16#u8, 16#u8, 19#u8, 19#u8, 20#u8, 20#u8, 21#u8, 21#u8, 22#u8,
    22#u8, 3#u8, 5#u8, 5#u8, 5#u8, 6#u8, 8#u8, 9#u8, 9#u8, 10#u8, 10#u8, 11#u8,
    14#u8, 18#u8, 18#u8, 20#u8, 20#u8, 0#u8, 1#u8, 1#u8, 3#u8, 8#u8, 9#u8,
    9#u8, 10#u8, 10#u8, 11#u8, 18#u8, 18#u8, 21#u8, 21#u8, 22#u8, 22#u8, 0#u8,
    5#u8, 9#u8, 9#u8, 10#u8, 10#u8, 11#u8, 14#u8, 14#u8, 15#u8, 17#u8, 17#u8,
    20#u8, 20#u8, 22#u8, 22#u8, 4#u8, 6#u8, 8#u8, 10#u8, 10#u8, 11#u8, 12#u8,
    12#u8, 16#u8, 16#u8, 18#u8, 18#u8, 22#u8, 22#u8, 23#u8, 23#u8, 0#u8, 2#u8,
    2#u8, 5#u8, 9#u8, 9#u8, 10#u8, 10#u8, 12#u8, 12#u8, 14#u8, 15#u8, 19#u8,
    19#u8, 20#u8, 20#u8, 0#u8, 3#u8, 5#u8, 6#u8, 10#u8, 11#u8, 14#u8, 15#u8,
    17#u8, 17#u8, 18#u8, 18#u8, 20#u8, 20#u8, 23#u8, 23#u8, 4#u8, 9#u8, 10#u8,
    11#u8, 15#u8, 16#u8, 19#u8, 19#u8, 20#u8, 20#u8, 21#u8, 21#u8, 22#u8,
    22#u8, 23#u8, 23#u8, 0#u8, 1#u8, 2#u8, 6#u8, 7#u8, 12#u8, 12#u8, 13#u8,
    14#u8, 15#u8, 19#u8, 19#u8, 20#u8, 20#u8, 24#u8, 24#u8, 0#u8, 1#u8, 3#u8,
    4#u8, 8#u8, 9#u8, 11#u8, 12#u8, 12#u8, 13#u8, 15#u8, 16#u8, 18#u8, 18#u8,
    19#u8, 19#u8, 2#u8, 4#u8, 5#u8, 7#u8, 8#u8, 9#u8, 10#u8, 10#u8, 10#u8,
    11#u8, 14#u8, 15#u8, 20#u8, 20#u8, 22#u8, 22#u8, 5#u8, 8#u8, 10#u8, 12#u8,
    15#u8, 16#u8, 17#u8, 19#u8, 19#u8, 21#u8, 21#u8, 22#u8, 23#u8, 23#u8,
    24#u8, 24#u8, 5#u8, 6#u8, 7#u8, 8#u8, 10#u8, 13#u8, 15#u8, 16#u8, 17#u8,
    18#u8, 20#u8, 21#u8, 22#u8, 23#u8, 23#u8, 23#u8, 0#u8, 4#u8, 5#u8, 6#u8,
    9#u8, 10#u8, 11#u8, 13#u8, 14#u8, 16#u8, 18#u8, 20#u8, 24#u8, 24#u8, 25#u8,
    25#u8, 0#u8, 4#u8, 7#u8, 11#u8, 12#u8, 13#u8, 15#u8, 18#u8, 21#u8, 21#u8,
    23#u8, 23#u8, 24#u8, 24#u8, 25#u8, 25#u8, 4#u8, 7#u8, 10#u8, 11#u8, 12#u8,
    15#u8, 16#u8, 17#u8, 19#u8, 19#u8, 20#u8, 20#u8, 21#u8, 21#u8, 25#u8,
    25#u8, 0#u8, 4#u8, 8#u8, 9#u8, 10#u8, 12#u8, 14#u8, 15#u8, 18#u8, 19#u8,
    20#u8, 20#u8, 23#u8, 23#u8, 24#u8, 24#u8, 4#u8, 9#u8, 11#u8, 12#u8, 13#u8,
    14#u8, 15#u8, 16#u8, 21#u8, 21#u8, 23#u8, 23#u8, 24#u8, 24#u8, 26#u8,
    26#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 19#u8,
    19#u8, 21#u8, 21#u8, 22#u8, 22#u8, 24#u8, 24#u8, 10#u8, 10#u8, 12#u8,
    12#u8, 13#u8, 14#u8, 17#u8, 17#u8, 19#u8, 19#u8, 21#u8, 21#u8, 22#u8,
    22#u8, 23#u8, 23#u8, 10#u8, 10#u8, 12#u8, 12#u8, 17#u8, 17#u8, 18#u8,
    18#u8, 19#u8, 19#u8, 21#u8, 21#u8, 25#u8, 25#u8, 26#u8, 26#u8, 4#u8, 4#u8,
    4#u8, 4#u8, 4#u8, 4#u8, 4#u8, 4#u8, 4#u8, 4#u8, 4#u8, 4#u8, 4#u8, 4#u8,
    4#u8, 4#u8, 12#u8, 13#u8, 14#u8, 16#u8, 17#u8, 19#u8, 20#u8, 21#u8, 23#u8,
    23#u8, 23#u8, 25#u8, 25#u8, 25#u8, 26#u8, 27#u8
    ]

/-- [frazil::tables::deeper::WHOLE_CELLS_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.WHOLE_CELLS_2 : Array (Std.U64 × Std.U8) 32#usize :=
  Array.make 32#usize [
    (0#u64, 0#u8), (8051453535965686244#u64, 0#u8), (3567029930982736271#u64,
    1#u8), (3287924720603809821#u64, 2#u8), (1964845342955923712#u64, 3#u8),
    (8228806418391994112#u64, 4#u8), (8775506431682192128#u64, 0#u8),
    (3894107373658188480#u64, 0#u8), (1524954358408158752#u64, 0#u8),
    (527010124367812912#u64, 0#u8), (160729006868455276#u64, 0#u8),
    (43259625333512656#u64, 1#u8), (10275061642978557#u64, 1#u8),
    (2153769924047773#u64, 1#u8), (398407375628605#u64, 1#u8),
    (65038216199928#u64, 1#u8), (9369643407193#u64, 1#u8), (1191216481885#u64,
    1#u8), (133650785204#u64, 2#u8), (13233219773#u64, 2#u8), (1156305857#u64,
    2#u8), (89164733#u64, 2#u8), (6067736#u64, 2#u8), (364395#u64, 2#u8),
    (19312#u64, 3#u8), (903#u64, 3#u8), (37#u64, 3#u8), (1#u64, 3#u8), (0#u64,
    4#u8), (0#u64, 4#u8), (0#u64, 4#u8), (0#u64, 5#u8)
    ]

/-- [frazil::tables::deeper::whole]:
    Source: 'frazil/src/tables/deeper.rs' -/
def _root_.frazil.tables.deeper.whole : Result (Array tables.levers.Deeper 2#usize) := do
  let s ← lift (Array.to_slice tables.deeper.WHOLE_OWN_1)
  let s1 ← lift (Array.to_slice tables.deeper.WHOLE_HALVES_1)
  let s2 ← lift (Array.to_slice tables.deeper.WHOLE_DEEP_1)
  let s3 ← lift (Array.to_slice tables.deeper.WHOLE_CELLS_1)
  let d ← tables.deeper.part s s1 s2 51#usize s3
  let s4 ← lift (Array.to_slice tables.deeper.WHOLE_OWN_2)
  let s5 ← lift (Array.to_slice tables.deeper.WHOLE_HALVES_2)
  let s6 ← lift (Array.to_slice tables.deeper.WHOLE_DEEP_2)
  let s7 ← lift (Array.to_slice tables.deeper.WHOLE_CELLS_2)
  let d1 ← tables.deeper.part s4 s5 s6 63#usize s7
  ok (Array.make 2#usize [ d, d1 ])

/-- [frazil::tables::deeper::HALF_OWN_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_OWN_1 : Array Std.U8 68#usize :=
  Array.make 68#usize [
    2#u8, 1#u8, 1#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8,
    3#u8, 2#u8, 0#u8, 0#u8, 4#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    4#u8, 3#u8, 2#u8, 0#u8, 5#u8, 4#u8, 0#u8, 0#u8, 5#u8, 2#u8, 0#u8, 0#u8,
    6#u8, 3#u8, 2#u8, 0#u8, 5#u8, 4#u8, 2#u8, 0#u8, 6#u8, 3#u8, 2#u8, 1#u8,
    4#u8, 2#u8, 1#u8, 0#u8, 7#u8, 6#u8, 2#u8, 1#u8, 4#u8, 2#u8, 1#u8, 0#u8,
    5#u8, 7#u8, 3#u8, 1#u8, 7#u8, 2#u8, 1#u8, 0#u8
    ]

/-- [frazil::tables::deeper::HALF_HALVES_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_HALVES_1 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    2#u8, 1#u8, 3#u8, 3#u8, 4#u8, 0#u8, 4#u8, 5#u8, 5#u8, 5#u8, 4#u8, 5#u8,
    4#u8, 6#u8, 4#u8, 3#u8, 6#u8
    ]

/-- [frazil::tables::deeper::HALF_DEEP_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_DEEP_1 : Array Std.U8 288#usize :=
  Array.make 288#usize [
    0#u8, 0#u8, 3#u8, 3#u8, 4#u8, 4#u8, 5#u8, 5#u8, 1#u8, 1#u8, 2#u8, 2#u8,
    6#u8, 6#u8, 8#u8, 8#u8, 0#u8, 0#u8, 4#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8,
    1#u8, 1#u8, 3#u8, 4#u8, 7#u8, 7#u8, 8#u8, 8#u8, 1#u8, 1#u8, 4#u8, 5#u8,
    6#u8, 6#u8, 7#u8, 7#u8, 1#u8, 1#u8, 2#u8, 2#u8, 4#u8, 6#u8, 8#u8, 8#u8,
    2#u8, 2#u8, 3#u8, 4#u8, 7#u8, 7#u8, 9#u8, 9#u8, 0#u8, 2#u8, 2#u8, 6#u8,
    7#u8, 7#u8, 8#u8, 8#u8, 1#u8, 3#u8, 5#u8, 6#u8, 8#u8, 8#u8, 9#u8, 9#u8,
    2#u8, 2#u8, 4#u8, 5#u8, 8#u8, 8#u8, 9#u8, 9#u8, 2#u8, 4#u8, 6#u8, 6#u8,
    6#u8, 7#u8, 9#u8, 9#u8, 0#u8, 2#u8, 3#u8, 4#u8, 5#u8, 8#u8, 10#u8, 10#u8,
    1#u8, 2#u8, 3#u8, 6#u8, 7#u8, 7#u8, 9#u8, 9#u8, 3#u8, 4#u8, 6#u8, 7#u8,
    7#u8, 8#u8, 9#u8, 9#u8, 0#u8, 1#u8, 5#u8, 7#u8, 7#u8, 7#u8, 9#u8, 9#u8,
    0#u8, 1#u8, 4#u8, 5#u8, 9#u8, 9#u8, 10#u8, 10#u8, 0#u8, 1#u8, 2#u8, 3#u8,
    4#u8, 6#u8, 10#u8, 10#u8, 0#u8, 1#u8, 2#u8, 7#u8, 9#u8, 9#u8, 11#u8, 11#u8,
    0#u8, 1#u8, 2#u8, 4#u8, 9#u8, 9#u8, 10#u8, 10#u8, 2#u8, 4#u8, 6#u8, 7#u8,
    9#u8, 9#u8, 9#u8, 10#u8, 0#u8, 1#u8, 3#u8, 4#u8, 8#u8, 9#u8, 11#u8, 11#u8,
    0#u8, 2#u8, 3#u8, 5#u8, 7#u8, 8#u8, 10#u8, 10#u8, 0#u8, 1#u8, 2#u8, 7#u8,
    8#u8, 9#u8, 9#u8, 9#u8, 0#u8, 1#u8, 2#u8, 4#u8, 5#u8, 8#u8, 11#u8, 11#u8,
    1#u8, 3#u8, 5#u8, 9#u8, 9#u8, 9#u8, 12#u8, 12#u8, 1#u8, 3#u8, 8#u8, 10#u8,
    10#u8, 10#u8, 12#u8, 12#u8, 0#u8, 1#u8, 2#u8, 5#u8, 8#u8, 9#u8, 11#u8,
    11#u8, 2#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 10#u8, 12#u8, 0#u8, 1#u8, 2#u8,
    3#u8, 4#u8, 5#u8, 9#u8, 10#u8, 1#u8, 2#u8, 4#u8, 7#u8, 8#u8, 10#u8, 12#u8,
    12#u8, 3#u8, 4#u8, 9#u8, 10#u8, 11#u8, 12#u8, 12#u8, 12#u8, 0#u8, 1#u8,
    2#u8, 4#u8, 5#u8, 7#u8, 13#u8, 13#u8, 1#u8, 2#u8, 4#u8, 6#u8, 12#u8, 12#u8,
    13#u8, 13#u8, 0#u8, 2#u8, 7#u8, 9#u8, 11#u8, 11#u8, 12#u8, 12#u8, 1#u8,
    2#u8, 4#u8, 5#u8, 6#u8, 7#u8, 9#u8, 10#u8, 10#u8, 11#u8, 11#u8, 11#u8,
    12#u8, 12#u8, 12#u8, 13#u8
    ]

/-- [frazil::tables::deeper::HALF_CELLS_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_CELLS_1 : Array (Std.U64 × Std.U8) 16#usize :=
  Array.make 16#usize [
    (0#u64, 0#u8), (1235620135862141#u64, 0#u8), (949791043860975#u64, 1#u8),
    (1770456736884304#u64, 0#u8), (395042295236861#u64, 0#u8),
    (60581698088393#u64, 0#u8), (6385264001157#u64, 0#u8), (462546972843#u64,
    0#u8), (23028857760#u64, 0#u8), (788004179#u64, 0#u8), (18532082#u64,
    1#u8), (299543#u64, 1#u8), (3327#u64, 1#u8), (25#u64, 1#u8), (0#u64, 2#u8),
    (0#u64, 2#u8)
    ]

/-- [frazil::tables::deeper::HALF_OWN_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_OWN_2 : Array Std.U8 136#usize :=
  Array.make 136#usize [
    4#u8, 3#u8, 3#u8, 2#u8, 2#u8, 2#u8, 1#u8, 1#u8, 5#u8, 1#u8, 1#u8, 1#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 6#u8, 4#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    7#u8, 5#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8, 3#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 5#u8, 3#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8,
    9#u8, 8#u8, 5#u8, 4#u8, 2#u8, 0#u8, 0#u8, 0#u8, 7#u8, 6#u8, 5#u8, 1#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 10#u8, 4#u8, 3#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8,
    8#u8, 4#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 11#u8, 7#u8, 6#u8, 5#u8,
    4#u8, 3#u8, 2#u8, 1#u8, 10#u8, 8#u8, 6#u8, 5#u8, 4#u8, 1#u8, 0#u8, 0#u8,
    12#u8, 9#u8, 7#u8, 5#u8, 3#u8, 2#u8, 0#u8, 0#u8, 11#u8, 10#u8, 9#u8, 7#u8,
    4#u8, 0#u8, 0#u8, 0#u8, 11#u8, 10#u8, 6#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    13#u8, 9#u8, 8#u8, 6#u8, 5#u8, 3#u8, 2#u8, 0#u8, 14#u8, 13#u8, 8#u8, 7#u8,
    6#u8, 4#u8, 1#u8, 0#u8
    ]

/-- [frazil::tables::deeper::HALF_HALVES_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_HALVES_2 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    4#u8, 5#u8, 6#u8, 7#u8, 6#u8, 8#u8, 9#u8, 7#u8, 10#u8, 8#u8, 11#u8, 10#u8,
    12#u8, 11#u8, 11#u8, 13#u8, 12#u8
    ]

/-- [frazil::tables::deeper::HALF_DEEP_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_DEEP_2 : Array Std.U8 768#usize :=
  Array.make 768#usize [
    0#u8, 0#u8, 1#u8, 1#u8, 2#u8, 2#u8, 3#u8, 3#u8, 4#u8, 4#u8, 5#u8, 5#u8,
    7#u8, 7#u8, 10#u8, 10#u8, 0#u8, 2#u8, 3#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8,
    9#u8, 9#u8, 10#u8, 10#u8, 12#u8, 12#u8, 13#u8, 13#u8, 0#u8, 0#u8, 0#u8,
    1#u8, 2#u8, 2#u8, 2#u8, 3#u8, 3#u8, 4#u8, 5#u8, 5#u8, 7#u8, 10#u8, 12#u8,
    12#u8, 0#u8, 6#u8, 6#u8, 8#u8, 8#u8, 10#u8, 11#u8, 11#u8, 12#u8, 12#u8,
    13#u8, 13#u8, 14#u8, 14#u8, 15#u8, 15#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    1#u8, 4#u8, 4#u8, 5#u8, 5#u8, 10#u8, 10#u8, 10#u8, 10#u8, 12#u8, 12#u8,
    2#u8, 3#u8, 5#u8, 7#u8, 7#u8, 7#u8, 9#u8, 9#u8, 11#u8, 11#u8, 13#u8, 13#u8,
    14#u8, 14#u8, 15#u8, 15#u8, 1#u8, 1#u8, 3#u8, 4#u8, 4#u8, 4#u8, 8#u8, 8#u8,
    9#u8, 9#u8, 13#u8, 13#u8, 15#u8, 15#u8, 16#u8, 16#u8, 1#u8, 1#u8, 2#u8,
    3#u8, 4#u8, 5#u8, 6#u8, 6#u8, 12#u8, 12#u8, 12#u8, 13#u8, 13#u8, 13#u8,
    16#u8, 16#u8, 0#u8, 1#u8, 3#u8, 4#u8, 5#u8, 6#u8, 6#u8, 7#u8, 10#u8, 11#u8,
    11#u8, 12#u8, 14#u8, 14#u8, 15#u8, 15#u8, 0#u8, 5#u8, 6#u8, 6#u8, 7#u8,
    8#u8, 8#u8, 10#u8, 11#u8, 11#u8, 13#u8, 13#u8, 15#u8, 15#u8, 17#u8, 17#u8,
    0#u8, 3#u8, 3#u8, 6#u8, 6#u8, 8#u8, 8#u8, 9#u8, 9#u8, 10#u8, 11#u8, 11#u8,
    12#u8, 12#u8, 14#u8, 14#u8, 0#u8, 1#u8, 1#u8, 8#u8, 8#u8, 10#u8, 10#u8,
    10#u8, 10#u8, 10#u8, 14#u8, 14#u8, 16#u8, 16#u8, 17#u8, 17#u8, 1#u8, 1#u8,
    1#u8, 4#u8, 4#u8, 7#u8, 7#u8, 7#u8, 9#u8, 9#u8, 15#u8, 15#u8, 17#u8, 17#u8,
    18#u8, 18#u8, 0#u8, 1#u8, 2#u8, 4#u8, 5#u8, 7#u8, 9#u8, 9#u8, 14#u8, 14#u8,
    15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 3#u8, 4#u8, 6#u8, 6#u8, 7#u8,
    8#u8, 8#u8, 11#u8, 11#u8, 12#u8, 15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8,
    4#u8, 7#u8, 8#u8, 8#u8, 9#u8, 9#u8, 10#u8, 11#u8, 11#u8, 12#u8, 13#u8,
    13#u8, 14#u8, 14#u8, 18#u8, 18#u8, 2#u8, 6#u8, 6#u8, 6#u8, 7#u8, 8#u8,
    8#u8, 9#u8, 9#u8, 11#u8, 11#u8, 11#u8, 18#u8, 18#u8, 19#u8, 19#u8, 1#u8,
    2#u8, 4#u8, 5#u8, 6#u8, 7#u8, 8#u8, 8#u8, 12#u8, 13#u8, 17#u8, 17#u8,
    18#u8, 18#u8, 19#u8, 19#u8, 0#u8, 4#u8, 6#u8, 7#u8, 11#u8, 11#u8, 12#u8,
    13#u8, 14#u8, 14#u8, 14#u8, 15#u8, 18#u8, 18#u8, 19#u8, 19#u8, 0#u8, 1#u8,
    2#u8, 3#u8, 5#u8, 7#u8, 9#u8, 13#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8,
    18#u8, 20#u8, 20#u8, 4#u8, 7#u8, 11#u8, 11#u8, 12#u8, 13#u8, 14#u8, 14#u8,
    15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 19#u8, 19#u8, 0#u8, 1#u8, 4#u8,
    5#u8, 6#u8, 7#u8, 8#u8, 8#u8, 9#u8, 9#u8, 11#u8, 11#u8, 17#u8, 17#u8,
    19#u8, 19#u8, 2#u8, 3#u8, 4#u8, 7#u8, 8#u8, 8#u8, 9#u8, 11#u8, 11#u8,
    13#u8, 15#u8, 15#u8, 18#u8, 18#u8, 20#u8, 20#u8, 4#u8, 5#u8, 6#u8, 8#u8,
    8#u8, 10#u8, 12#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 20#u8, 20#u8, 21#u8,
    21#u8, 0#u8, 1#u8, 2#u8, 3#u8, 5#u8, 9#u8, 11#u8, 11#u8, 11#u8, 12#u8,
    14#u8, 16#u8, 16#u8, 16#u8, 19#u8, 19#u8, 0#u8, 1#u8, 2#u8, 3#u8, 7#u8,
    13#u8, 14#u8, 15#u8, 16#u8, 17#u8, 19#u8, 19#u8, 20#u8, 20#u8, 21#u8,
    21#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8, 9#u8, 10#u8, 11#u8, 12#u8,
    18#u8, 18#u8, 20#u8, 20#u8, 21#u8, 21#u8, 0#u8, 5#u8, 6#u8, 12#u8, 14#u8,
    14#u8, 16#u8, 16#u8, 17#u8, 17#u8, 19#u8, 19#u8, 20#u8, 20#u8, 22#u8,
    22#u8, 0#u8, 6#u8, 7#u8, 9#u8, 11#u8, 11#u8, 11#u8, 12#u8, 14#u8, 14#u8,
    16#u8, 16#u8, 17#u8, 17#u8, 21#u8, 21#u8, 1#u8, 2#u8, 3#u8, 7#u8, 8#u8,
    8#u8, 10#u8, 13#u8, 14#u8, 15#u8, 18#u8, 18#u8, 19#u8, 19#u8, 22#u8, 22#u8,
    0#u8, 2#u8, 4#u8, 7#u8, 8#u8, 8#u8, 8#u8, 9#u8, 11#u8, 12#u8, 15#u8, 16#u8,
    18#u8, 18#u8, 22#u8, 22#u8, 0#u8, 2#u8, 6#u8, 7#u8, 9#u8, 11#u8, 13#u8,
    15#u8, 17#u8, 17#u8, 18#u8, 18#u8, 22#u8, 22#u8, 23#u8, 23#u8, 1#u8, 3#u8,
    4#u8, 5#u8, 6#u8, 8#u8, 8#u8, 10#u8, 16#u8, 16#u8, 17#u8, 17#u8, 20#u8,
    20#u8, 21#u8, 21#u8, 2#u8, 3#u8, 8#u8, 8#u8, 11#u8, 11#u8, 15#u8, 15#u8,
    16#u8, 16#u8, 17#u8, 17#u8, 19#u8, 19#u8, 23#u8, 23#u8, 1#u8, 1#u8, 2#u8,
    4#u8, 5#u8, 11#u8, 11#u8, 12#u8, 12#u8, 12#u8, 15#u8, 15#u8, 18#u8, 18#u8,
    20#u8, 20#u8, 0#u8, 6#u8, 6#u8, 8#u8, 8#u8, 9#u8, 11#u8, 11#u8, 13#u8,
    15#u8, 15#u8, 15#u8, 17#u8, 17#u8, 24#u8, 24#u8, 0#u8, 2#u8, 3#u8, 4#u8,
    7#u8, 10#u8, 11#u8, 11#u8, 14#u8, 14#u8, 20#u8, 20#u8, 22#u8, 22#u8, 23#u8,
    23#u8, 0#u8, 2#u8, 6#u8, 6#u8, 7#u8, 8#u8, 8#u8, 11#u8, 12#u8, 12#u8,
    12#u8, 14#u8, 15#u8, 15#u8, 23#u8, 23#u8, 4#u8, 8#u8, 8#u8, 8#u8, 9#u8,
    11#u8, 13#u8, 15#u8, 18#u8, 18#u8, 20#u8, 20#u8, 21#u8, 21#u8, 22#u8,
    22#u8, 0#u8, 4#u8, 5#u8, 7#u8, 10#u8, 12#u8, 16#u8, 17#u8, 18#u8, 20#u8,
    20#u8, 20#u8, 22#u8, 22#u8, 22#u8, 23#u8, 1#u8, 4#u8, 5#u8, 6#u8, 7#u8,
    8#u8, 10#u8, 12#u8, 13#u8, 15#u8, 17#u8, 19#u8, 24#u8, 24#u8, 25#u8, 25#u8,
    1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 10#u8, 11#u8, 13#u8, 15#u8, 16#u8, 17#u8,
    19#u8, 22#u8, 22#u8, 23#u8, 23#u8, 1#u8, 7#u8, 8#u8, 9#u8, 11#u8, 12#u8,
    15#u8, 17#u8, 18#u8, 19#u8, 21#u8, 21#u8, 22#u8, 22#u8, 25#u8, 25#u8, 4#u8,
    6#u8, 12#u8, 13#u8, 15#u8, 16#u8, 18#u8, 19#u8, 21#u8, 21#u8, 23#u8, 23#u8,
    24#u8, 24#u8, 25#u8, 25#u8, 1#u8, 3#u8, 4#u8, 6#u8, 8#u8, 10#u8, 11#u8,
    12#u8, 21#u8, 21#u8, 22#u8, 22#u8, 23#u8, 23#u8, 25#u8, 25#u8, 1#u8, 3#u8,
    4#u8, 9#u8, 12#u8, 13#u8, 14#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 21#u8,
    21#u8, 26#u8, 26#u8, 1#u8, 2#u8, 4#u8, 5#u8, 7#u8, 8#u8, 8#u8, 8#u8, 13#u8,
    15#u8, 16#u8, 16#u8, 16#u8, 17#u8, 17#u8, 17#u8, 19#u8, 20#u8, 20#u8,
    20#u8, 21#u8, 21#u8, 22#u8, 22#u8, 23#u8, 24#u8, 24#u8, 25#u8, 25#u8,
    26#u8, 26#u8, 26#u8
    ]

/-- [frazil::tables::deeper::HALF_CELLS_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.HALF_CELLS_2 : Array (Std.U64 × Std.U8) 32#usize :=
  Array.make 32#usize [
    (0#u64, 0#u8), (533755111834432921#u64, 0#u8), (1983269461839359339#u64,
    1#u8), (987179536655059709#u64, 2#u8), (8384689503270971088#u64, 3#u8),
    (3346960545819939041#u64, 4#u8), (5937804668886111308#u64, 0#u8),
    (2475245246728341201#u64, 0#u8), (910591838128691031#u64, 0#u8),
    (295625887004854546#u64, 0#u8), (84698234702939364#u64, 0#u8),
    (21415067427666740#u64, 0#u8), (4778347424724702#u64, 0#u8),
    (940912396110187#u64, 0#u8), (163506057513474#u64, 1#u8),
    (25074466028923#u64, 1#u8), (3393459962031#u64, 1#u8), (405290995959#u64,
    1#u8), (42717356696#u64, 1#u8), (3973333113#u64, 1#u8), (326151043#u64,
    1#u8), (23626302#u64, 2#u8), (1510378#u64, 2#u8), (85209#u64, 2#u8),
    (4242#u64, 2#u8), (186#u64, 2#u8), (7#u64, 3#u8), (0#u64, 3#u8), (0#u64,
    3#u8), (0#u64, 3#u8), (0#u64, 4#u8), (0#u64, 5#u8)
    ]

/-- [frazil::tables::deeper::half]:
    Source: 'frazil/src/tables/deeper.rs' -/
def _root_.frazil.tables.deeper.half : Result (Array tables.levers.Deeper 2#usize) := do
  let s ← lift (Array.to_slice tables.deeper.HALF_OWN_1)
  let s1 ← lift (Array.to_slice tables.deeper.HALF_HALVES_1)
  let s2 ← lift (Array.to_slice tables.deeper.HALF_DEEP_1)
  let s3 ← lift (Array.to_slice tables.deeper.HALF_CELLS_1)
  let d ← tables.deeper.part s s1 s2 51#usize s3
  let s4 ← lift (Array.to_slice tables.deeper.HALF_OWN_2)
  let s5 ← lift (Array.to_slice tables.deeper.HALF_HALVES_2)
  let s6 ← lift (Array.to_slice tables.deeper.HALF_DEEP_2)
  let s7 ← lift (Array.to_slice tables.deeper.HALF_CELLS_2)
  let d1 ← tables.deeper.part s4 s5 s6 63#usize s7
  ok (Array.make 2#usize [ d, d1 ])

/-- [frazil::tables::deeper::SMALL_WHOLE_OWN_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_OWN_1 : Array Std.U8 68#usize :=
  Array.make 68#usize [
    2#u8, 1#u8, 1#u8, 1#u8, 3#u8, 2#u8, 0#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8,
    1#u8, 0#u8, 0#u8, 0#u8, 4#u8, 3#u8, 0#u8, 0#u8, 4#u8, 0#u8, 0#u8, 0#u8,
    5#u8, 4#u8, 3#u8, 1#u8, 4#u8, 1#u8, 0#u8, 0#u8, 4#u8, 3#u8, 2#u8, 0#u8,
    4#u8, 1#u8, 0#u8, 0#u8, 6#u8, 5#u8, 4#u8, 0#u8, 6#u8, 2#u8, 0#u8, 0#u8,
    5#u8, 4#u8, 3#u8, 0#u8, 5#u8, 0#u8, 0#u8, 0#u8, 6#u8, 7#u8, 5#u8, 0#u8,
    4#u8, 2#u8, 1#u8, 0#u8, 7#u8, 7#u8, 4#u8, 1#u8
    ]

/-- [frazil::tables::deeper::SMALL_WHOLE_HALVES_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_HALVES_1 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    2#u8, 3#u8, 2#u8, 1#u8, 4#u8, 4#u8, 5#u8, 4#u8, 4#u8, 4#u8, 6#u8, 6#u8,
    5#u8, 5#u8, 5#u8, 4#u8, 6#u8
    ]

/-- [frazil::tables::deeper::SMALL_WHOLE_DEEP_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_DEEP_1 : Array Std.U8 288#usize :=
  Array.make 288#usize [
    0#u8, 0#u8, 0#u8, 1#u8, 1#u8, 5#u8, 5#u8, 5#u8, 1#u8, 3#u8, 3#u8, 4#u8,
    4#u8, 5#u8, 6#u8, 6#u8, 0#u8, 3#u8, 3#u8, 3#u8, 5#u8, 6#u8, 8#u8, 8#u8,
    1#u8, 2#u8, 2#u8, 3#u8, 7#u8, 7#u8, 8#u8, 8#u8, 0#u8, 1#u8, 2#u8, 2#u8,
    6#u8, 6#u8, 7#u8, 7#u8, 0#u8, 3#u8, 4#u8, 4#u8, 7#u8, 7#u8, 8#u8, 8#u8,
    2#u8, 2#u8, 3#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8, 0#u8, 4#u8, 4#u8, 5#u8,
    6#u8, 6#u8, 9#u8, 9#u8, 0#u8, 3#u8, 3#u8, 5#u8, 5#u8, 5#u8, 8#u8, 8#u8,
    3#u8, 3#u8, 5#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8, 2#u8, 2#u8, 5#u8, 5#u8,
    6#u8, 8#u8, 9#u8, 9#u8, 0#u8, 2#u8, 2#u8, 3#u8, 4#u8, 6#u8, 9#u8, 9#u8,
    1#u8, 3#u8, 4#u8, 6#u8, 7#u8, 8#u8, 9#u8, 9#u8, 0#u8, 2#u8, 2#u8, 6#u8,
    9#u8, 9#u8, 10#u8, 10#u8, 0#u8, 1#u8, 3#u8, 4#u8, 4#u8, 5#u8, 7#u8, 7#u8,
    2#u8, 2#u8, 4#u8, 4#u8, 7#u8, 7#u8, 8#u8, 8#u8, 3#u8, 3#u8, 7#u8, 7#u8,
    9#u8, 9#u8, 10#u8, 10#u8, 1#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8, 10#u8, 10#u8,
    3#u8, 4#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8, 8#u8, 0#u8, 2#u8, 2#u8, 4#u8,
    5#u8, 6#u8, 9#u8, 9#u8, 0#u8, 1#u8, 3#u8, 8#u8, 10#u8, 10#u8, 11#u8, 11#u8,
    0#u8, 1#u8, 2#u8, 3#u8, 6#u8, 7#u8, 7#u8, 7#u8, 1#u8, 3#u8, 9#u8, 9#u8,
    10#u8, 10#u8, 11#u8, 11#u8, 0#u8, 5#u8, 6#u8, 6#u8, 9#u8, 9#u8, 11#u8,
    11#u8, 0#u8, 1#u8, 1#u8, 2#u8, 2#u8, 4#u8, 11#u8, 11#u8, 2#u8, 2#u8, 3#u8,
    6#u8, 7#u8, 7#u8, 11#u8, 11#u8, 2#u8, 2#u8, 4#u8, 7#u8, 8#u8, 8#u8, 11#u8,
    11#u8, 2#u8, 2#u8, 3#u8, 6#u8, 7#u8, 8#u8, 12#u8, 12#u8, 0#u8, 5#u8, 6#u8,
    7#u8, 10#u8, 10#u8, 11#u8, 11#u8, 0#u8, 3#u8, 5#u8, 8#u8, 10#u8, 10#u8,
    11#u8, 11#u8, 0#u8, 5#u8, 10#u8, 10#u8, 11#u8, 11#u8, 12#u8, 12#u8, 2#u8,
    4#u8, 4#u8, 4#u8, 6#u8, 7#u8, 12#u8, 12#u8, 1#u8, 3#u8, 9#u8, 9#u8, 10#u8,
    10#u8, 11#u8, 11#u8, 0#u8, 1#u8, 2#u8, 2#u8, 3#u8, 6#u8, 8#u8, 8#u8, 1#u8,
    2#u8, 2#u8, 2#u8, 4#u8, 4#u8, 5#u8, 7#u8, 7#u8, 9#u8, 9#u8, 9#u8, 10#u8,
    10#u8, 12#u8, 13#u8
    ]

/-- [frazil::tables::deeper::SMALL_WHOLE_CELLS_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_CELLS_1 : Array (Std.U64 × Std.U8) 16#usize :=
  Array.make 16#usize [
    (0#u64, 0#u8), (1068456369935161#u64, 0#u8), (1516404241768886#u64, 1#u8),
    (370568651698854#u64, 2#u8), (559876114842906#u64, 0#u8),
    (76893505423473#u64, 0#u8), (6793395090122#u64, 0#u8), (386085578186#u64,
    1#u8), (14114964132#u64, 1#u8), (331952139#u64, 1#u8), (5021930#u64, 1#u8),
    (48872#u64, 1#u8), (305#u64, 1#u8), (1#u64, 2#u8), (0#u64, 2#u8), (0#u64,
    3#u8)
    ]

/-- [frazil::tables::deeper::SMALL_WHOLE_OWN_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_OWN_2 : Array Std.U8 136#usize :=
  Array.make 136#usize [
    4#u8, 3#u8, 3#u8, 2#u8, 2#u8, 2#u8, 1#u8, 1#u8, 5#u8, 4#u8, 3#u8, 2#u8,
    1#u8, 1#u8, 1#u8, 1#u8, 6#u8, 5#u8, 1#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    7#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 6#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    5#u8, 3#u8, 2#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8, 8#u8, 7#u8, 5#u8,
    4#u8, 3#u8, 0#u8, 0#u8, 9#u8, 8#u8, 5#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    10#u8, 6#u8, 3#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 10#u8, 8#u8, 6#u8, 5#u8,
    4#u8, 2#u8, 1#u8, 0#u8, 11#u8, 9#u8, 7#u8, 5#u8, 4#u8, 2#u8, 1#u8, 0#u8,
    9#u8, 8#u8, 4#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 12#u8, 11#u8, 10#u8, 9#u8,
    6#u8, 3#u8, 2#u8, 1#u8, 10#u8, 9#u8, 8#u8, 7#u8, 6#u8, 5#u8, 4#u8, 3#u8,
    11#u8, 9#u8, 6#u8, 4#u8, 2#u8, 2#u8, 1#u8, 1#u8, 13#u8, 11#u8, 10#u8, 9#u8,
    4#u8, 3#u8, 1#u8, 0#u8
    ]

/-- [frazil::tables::deeper::SMALL_WHOLE_HALVES_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_HALVES_2 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    4#u8, 5#u8, 6#u8, 7#u8, 6#u8, 8#u8, 5#u8, 9#u8, 9#u8, 10#u8, 10#u8, 11#u8,
    9#u8, 12#u8, 10#u8, 11#u8, 13#u8
    ]

/-- [frazil::tables::deeper::SMALL_WHOLE_DEEP_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_DEEP_2 : Array Std.U8 768#usize :=
  Array.make 768#usize [
    0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 2#u8, 5#u8, 5#u8, 7#u8, 7#u8, 8#u8, 8#u8,
    10#u8, 10#u8, 11#u8, 11#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 6#u8,
    6#u8, 8#u8, 8#u8, 11#u8, 11#u8, 11#u8, 13#u8, 13#u8, 1#u8, 1#u8, 2#u8,
    2#u8, 4#u8, 4#u8, 5#u8, 5#u8, 7#u8, 7#u8, 8#u8, 8#u8, 9#u8, 9#u8, 14#u8,
    14#u8, 1#u8, 1#u8, 2#u8, 2#u8, 3#u8, 3#u8, 4#u8, 4#u8, 6#u8, 6#u8, 7#u8,
    7#u8, 8#u8, 8#u8, 12#u8, 12#u8, 1#u8, 1#u8, 2#u8, 2#u8, 6#u8, 6#u8, 7#u8,
    7#u8, 8#u8, 8#u8, 10#u8, 10#u8, 13#u8, 13#u8, 14#u8, 14#u8, 2#u8, 2#u8,
    7#u8, 7#u8, 8#u8, 8#u8, 9#u8, 9#u8, 10#u8, 10#u8, 12#u8, 12#u8, 14#u8,
    14#u8, 15#u8, 15#u8, 0#u8, 0#u8, 0#u8, 0#u8, 4#u8, 4#u8, 8#u8, 8#u8, 9#u8,
    9#u8, 10#u8, 10#u8, 11#u8, 11#u8, 12#u8, 12#u8, 0#u8, 0#u8, 4#u8, 4#u8,
    5#u8, 5#u8, 10#u8, 10#u8, 11#u8, 11#u8, 13#u8, 13#u8, 14#u8, 14#u8, 15#u8,
    15#u8, 1#u8, 1#u8, 3#u8, 3#u8, 5#u8, 5#u8, 6#u8, 6#u8, 7#u8, 7#u8, 10#u8,
    10#u8, 12#u8, 12#u8, 16#u8, 16#u8, 0#u8, 0#u8, 3#u8, 3#u8, 5#u8, 7#u8,
    8#u8, 8#u8, 8#u8, 10#u8, 10#u8, 11#u8, 13#u8, 13#u8, 15#u8, 15#u8, 0#u8,
    1#u8, 1#u8, 5#u8, 6#u8, 6#u8, 10#u8, 10#u8, 10#u8, 11#u8, 12#u8, 12#u8,
    13#u8, 13#u8, 14#u8, 14#u8, 1#u8, 1#u8, 3#u8, 3#u8, 4#u8, 4#u8, 6#u8, 6#u8,
    10#u8, 11#u8, 13#u8, 13#u8, 14#u8, 14#u8, 15#u8, 15#u8, 1#u8, 1#u8, 6#u8,
    6#u8, 9#u8, 9#u8, 12#u8, 12#u8, 14#u8, 14#u8, 15#u8, 15#u8, 16#u8, 16#u8,
    17#u8, 17#u8, 0#u8, 0#u8, 6#u8, 6#u8, 7#u8, 11#u8, 12#u8, 12#u8, 14#u8,
    14#u8, 15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 0#u8, 1#u8, 1#u8, 2#u8,
    2#u8, 6#u8, 6#u8, 7#u8, 9#u8, 9#u8, 10#u8, 10#u8, 12#u8, 12#u8, 14#u8,
    14#u8, 2#u8, 3#u8, 3#u8, 4#u8, 4#u8, 4#u8, 6#u8, 6#u8, 7#u8, 8#u8, 10#u8,
    10#u8, 11#u8, 13#u8, 15#u8, 15#u8, 2#u8, 3#u8, 3#u8, 4#u8, 5#u8, 7#u8,
    9#u8, 9#u8, 10#u8, 13#u8, 14#u8, 14#u8, 16#u8, 16#u8, 18#u8, 18#u8, 1#u8,
    2#u8, 4#u8, 7#u8, 8#u8, 9#u8, 11#u8, 12#u8, 12#u8, 13#u8, 14#u8, 14#u8,
    17#u8, 17#u8, 18#u8, 18#u8, 0#u8, 2#u8, 4#u8, 6#u8, 7#u8, 12#u8, 12#u8,
    12#u8, 13#u8, 14#u8, 15#u8, 15#u8, 17#u8, 17#u8, 18#u8, 18#u8, 0#u8, 1#u8,
    2#u8, 3#u8, 3#u8, 5#u8, 6#u8, 7#u8, 8#u8, 10#u8, 12#u8, 14#u8, 15#u8,
    15#u8, 18#u8, 18#u8, 0#u8, 1#u8, 4#u8, 5#u8, 6#u8, 7#u8, 10#u8, 11#u8,
    15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 19#u8, 19#u8, 0#u8, 2#u8, 3#u8,
    3#u8, 4#u8, 6#u8, 8#u8, 9#u8, 9#u8, 10#u8, 12#u8, 12#u8, 15#u8, 15#u8,
    19#u8, 19#u8, 0#u8, 2#u8, 3#u8, 3#u8, 5#u8, 10#u8, 14#u8, 14#u8, 16#u8,
    16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 19#u8, 19#u8, 1#u8, 4#u8, 6#u8, 6#u8,
    7#u8, 9#u8, 9#u8, 9#u8, 10#u8, 13#u8, 15#u8, 15#u8, 16#u8, 16#u8, 19#u8,
    19#u8, 3#u8, 4#u8, 5#u8, 6#u8, 10#u8, 11#u8, 12#u8, 12#u8, 13#u8, 14#u8,
    17#u8, 17#u8, 19#u8, 19#u8, 20#u8, 20#u8, 4#u8, 5#u8, 9#u8, 10#u8, 12#u8,
    14#u8, 15#u8, 15#u8, 15#u8, 17#u8, 18#u8, 18#u8, 19#u8, 19#u8, 20#u8,
    20#u8, 0#u8, 5#u8, 6#u8, 7#u8, 8#u8, 10#u8, 11#u8, 12#u8, 13#u8, 14#u8,
    18#u8, 18#u8, 19#u8, 19#u8, 20#u8, 20#u8, 1#u8, 3#u8, 3#u8, 5#u8, 7#u8,
    8#u8, 9#u8, 10#u8, 11#u8, 14#u8, 15#u8, 15#u8, 16#u8, 16#u8, 19#u8, 19#u8,
    2#u8, 3#u8, 3#u8, 8#u8, 11#u8, 14#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8,
    18#u8, 20#u8, 20#u8, 21#u8, 21#u8, 1#u8, 2#u8, 4#u8, 7#u8, 8#u8, 10#u8,
    12#u8, 12#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 19#u8, 19#u8, 1#u8,
    4#u8, 7#u8, 8#u8, 9#u8, 9#u8, 9#u8, 12#u8, 12#u8, 13#u8, 14#u8, 15#u8,
    17#u8, 17#u8, 21#u8, 21#u8, 5#u8, 7#u8, 8#u8, 9#u8, 10#u8, 12#u8, 13#u8,
    14#u8, 16#u8, 16#u8, 17#u8, 17#u8, 19#u8, 19#u8, 21#u8, 21#u8, 1#u8, 2#u8,
    3#u8, 3#u8, 4#u8, 6#u8, 7#u8, 8#u8, 9#u8, 14#u8, 17#u8, 17#u8, 18#u8,
    18#u8, 19#u8, 19#u8, 1#u8, 3#u8, 4#u8, 6#u8, 8#u8, 11#u8, 12#u8, 17#u8,
    18#u8, 18#u8, 19#u8, 19#u8, 21#u8, 21#u8, 22#u8, 22#u8, 0#u8, 1#u8, 2#u8,
    6#u8, 7#u8, 9#u8, 12#u8, 14#u8, 18#u8, 18#u8, 20#u8, 20#u8, 21#u8, 21#u8,
    22#u8, 22#u8, 4#u8, 7#u8, 8#u8, 10#u8, 11#u8, 14#u8, 16#u8, 16#u8, 17#u8,
    17#u8, 19#u8, 19#u8, 20#u8, 20#u8, 22#u8, 22#u8, 0#u8, 1#u8, 2#u8, 5#u8,
    6#u8, 7#u8, 9#u8, 9#u8, 10#u8, 12#u8, 14#u8, 16#u8, 16#u8, 18#u8, 22#u8,
    22#u8, 1#u8, 3#u8, 5#u8, 7#u8, 10#u8, 15#u8, 16#u8, 17#u8, 19#u8, 19#u8,
    20#u8, 20#u8, 21#u8, 21#u8, 23#u8, 23#u8, 0#u8, 2#u8, 4#u8, 5#u8, 6#u8,
    7#u8, 8#u8, 9#u8, 10#u8, 12#u8, 15#u8, 16#u8, 19#u8, 19#u8, 22#u8, 22#u8,
    2#u8, 5#u8, 6#u8, 7#u8, 10#u8, 12#u8, 13#u8, 14#u8, 17#u8, 17#u8, 19#u8,
    19#u8, 20#u8, 20#u8, 22#u8, 22#u8, 1#u8, 5#u8, 7#u8, 8#u8, 10#u8, 14#u8,
    15#u8, 15#u8, 16#u8, 16#u8, 19#u8, 19#u8, 22#u8, 22#u8, 23#u8, 23#u8, 0#u8,
    1#u8, 2#u8, 3#u8, 3#u8, 5#u8, 6#u8, 9#u8, 14#u8, 15#u8, 18#u8, 18#u8,
    20#u8, 20#u8, 21#u8, 21#u8, 0#u8, 1#u8, 2#u8, 4#u8, 6#u8, 12#u8, 17#u8,
    17#u8, 18#u8, 18#u8, 20#u8, 20#u8, 21#u8, 21#u8, 24#u8, 24#u8, 0#u8, 1#u8,
    2#u8, 3#u8, 3#u8, 5#u8, 6#u8, 8#u8, 10#u8, 13#u8, 15#u8, 15#u8, 16#u8,
    16#u8, 18#u8, 18#u8, 2#u8, 9#u8, 9#u8, 10#u8, 12#u8, 12#u8, 15#u8, 15#u8,
    16#u8, 16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 21#u8, 21#u8, 4#u8, 4#u8, 8#u8,
    9#u8, 9#u8, 11#u8, 12#u8, 12#u8, 15#u8, 15#u8, 19#u8, 19#u8, 20#u8, 20#u8,
    24#u8, 24#u8, 0#u8, 3#u8, 3#u8, 3#u8, 5#u8, 5#u8, 5#u8, 6#u8, 7#u8, 8#u8,
    9#u8, 9#u8, 11#u8, 12#u8, 12#u8, 13#u8, 13#u8, 14#u8, 15#u8, 16#u8, 17#u8,
    17#u8, 19#u8, 19#u8, 19#u8, 20#u8, 22#u8, 22#u8, 22#u8, 23#u8, 23#u8, 23#u8
    ]

/-- [frazil::tables::deeper::SMALL_WHOLE_CELLS_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_WHOLE_CELLS_2 : Array (Std.U64 × Std.U8) 32#usize :=
  Array.make 32#usize [
    (0#u64, 0#u8), (276374189617173204#u64, 0#u8), (8531402738610002572#u64,
    1#u8), (5798636943431734098#u64, 2#u8), (5322081315503993087#u64, 3#u8),
    (5144414452950009835#u64, 4#u8), (6399149698427418041#u64, 0#u8),
    (2460298708954898369#u64, 0#u8), (816557123585435979#u64, 0#u8),
    (233947532817586478#u64, 0#u8), (57860679767068620#u64, 1#u8),
    (12353265003669507#u64, 1#u8), (2276738486154654#u64, 1#u8),
    (362224402137226#u64, 1#u8), (49747976903905#u64, 1#u8),
    (5898020914109#u64, 1#u8), (603629362073#u64, 1#u8), (53329507114#u64,
    1#u8), (4067222648#u64, 1#u8), (267769735#u64, 2#u8), (15218021#u64, 2#u8),
    (746600#u64, 2#u8), (31619#u64, 2#u8), (1155#u64, 2#u8), (36#u64, 2#u8),
    (0#u64, 3#u8), (0#u64, 3#u8), (0#u64, 3#u8), (0#u64, 3#u8), (0#u64, 4#u8),
    (0#u64, 4#u8), (0#u64, 5#u8)
    ]

/-- [frazil::tables::deeper::small_whole]:
    Source: 'frazil/src/tables/deeper.rs' -/
def _root_.frazil.tables.deeper.small_whole
  : Result (Array tables.levers.Deeper 2#usize) := do
  let s ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_OWN_1)
  let s1 ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_HALVES_1)
  let s2 ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_DEEP_1)
  let s3 ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_CELLS_1)
  let d ← tables.deeper.part s s1 s2 51#usize s3
  let s4 ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_OWN_2)
  let s5 ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_HALVES_2)
  let s6 ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_DEEP_2)
  let s7 ← lift (Array.to_slice tables.deeper.SMALL_WHOLE_CELLS_2)
  let d1 ← tables.deeper.part s4 s5 s6 63#usize s7
  ok (Array.make 2#usize [ d, d1 ])

/-- [frazil::tables::deeper::SMALL_HALF_OWN_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_OWN_1 : Array Std.U8 68#usize :=
  Array.make 68#usize [
    2#u8, 1#u8, 1#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 2#u8, 1#u8, 0#u8, 0#u8, 4#u8, 3#u8, 0#u8, 0#u8,
    4#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 5#u8, 2#u8, 0#u8, 0#u8,
    3#u8, 1#u8, 0#u8, 0#u8, 5#u8, 4#u8, 3#u8, 2#u8, 4#u8, 2#u8, 1#u8, 0#u8,
    6#u8, 5#u8, 4#u8, 1#u8, 6#u8, 5#u8, 3#u8, 2#u8, 5#u8, 4#u8, 1#u8, 1#u8,
    5#u8, 4#u8, 2#u8, 1#u8, 7#u8, 5#u8, 1#u8, 0#u8
    ]

/-- [frazil::tables::deeper::SMALL_HALF_HALVES_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_HALVES_1 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    2#u8, 1#u8, 3#u8, 0#u8, 2#u8, 4#u8, 4#u8, 0#u8, 5#u8, 3#u8, 5#u8, 4#u8,
    6#u8, 6#u8, 5#u8, 5#u8, 7#u8
    ]

/-- [frazil::tables::deeper::SMALL_HALF_DEEP_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_DEEP_1 : Array Std.U8 288#usize :=
  Array.make 288#usize [
    0#u8, 0#u8, 2#u8, 2#u8, 4#u8, 4#u8, 6#u8, 6#u8, 0#u8, 1#u8, 1#u8, 5#u8,
    5#u8, 5#u8, 6#u8, 6#u8, 0#u8, 1#u8, 1#u8, 3#u8, 3#u8, 6#u8, 7#u8, 7#u8,
    1#u8, 1#u8, 2#u8, 2#u8, 5#u8, 5#u8, 6#u8, 6#u8, 0#u8, 1#u8, 1#u8, 2#u8,
    2#u8, 6#u8, 8#u8, 8#u8, 1#u8, 1#u8, 1#u8, 2#u8, 3#u8, 3#u8, 4#u8, 4#u8,
    0#u8, 3#u8, 3#u8, 5#u8, 5#u8, 6#u8, 7#u8, 7#u8, 1#u8, 1#u8, 2#u8, 3#u8,
    3#u8, 6#u8, 6#u8, 6#u8, 0#u8, 1#u8, 1#u8, 6#u8, 7#u8, 7#u8, 8#u8, 8#u8,
    1#u8, 2#u8, 2#u8, 4#u8, 4#u8, 6#u8, 6#u8, 6#u8, 0#u8, 3#u8, 3#u8, 5#u8,
    5#u8, 6#u8, 9#u8, 9#u8, 1#u8, 2#u8, 2#u8, 2#u8, 3#u8, 3#u8, 7#u8, 7#u8,
    2#u8, 3#u8, 3#u8, 6#u8, 7#u8, 7#u8, 9#u8, 9#u8, 1#u8, 1#u8, 4#u8, 4#u8,
    5#u8, 5#u8, 8#u8, 8#u8, 0#u8, 5#u8, 5#u8, 6#u8, 6#u8, 6#u8, 6#u8, 6#u8,
    1#u8, 2#u8, 4#u8, 4#u8, 8#u8, 8#u8, 9#u8, 9#u8, 1#u8, 2#u8, 5#u8, 5#u8,
    5#u8, 7#u8, 7#u8, 7#u8, 0#u8, 1#u8, 4#u8, 6#u8, 8#u8, 8#u8, 10#u8, 10#u8,
    1#u8, 6#u8, 7#u8, 7#u8, 9#u8, 9#u8, 10#u8, 10#u8, 3#u8, 4#u8, 7#u8, 7#u8,
    8#u8, 8#u8, 10#u8, 10#u8, 2#u8, 4#u8, 7#u8, 8#u8, 8#u8, 8#u8, 10#u8, 10#u8,
    0#u8, 3#u8, 4#u8, 6#u8, 9#u8, 9#u8, 10#u8, 10#u8, 0#u8, 3#u8, 4#u8, 5#u8,
    6#u8, 7#u8, 10#u8, 10#u8, 1#u8, 4#u8, 6#u8, 8#u8, 9#u8, 9#u8, 10#u8, 10#u8,
    0#u8, 2#u8, 5#u8, 7#u8, 10#u8, 10#u8, 11#u8, 11#u8, 2#u8, 6#u8, 9#u8, 9#u8,
    10#u8, 10#u8, 11#u8, 11#u8, 2#u8, 5#u8, 5#u8, 7#u8, 8#u8, 8#u8, 11#u8,
    11#u8, 0#u8, 5#u8, 6#u8, 8#u8, 8#u8, 10#u8, 11#u8, 11#u8, 1#u8, 4#u8, 5#u8,
    8#u8, 9#u8, 10#u8, 11#u8, 11#u8, 1#u8, 2#u8, 3#u8, 7#u8, 8#u8, 10#u8,
    11#u8, 11#u8, 2#u8, 3#u8, 4#u8, 6#u8, 7#u8, 11#u8, 11#u8, 11#u8, 0#u8,
    2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 12#u8, 12#u8, 7#u8, 8#u8, 8#u8, 9#u8, 9#u8,
    9#u8, 10#u8, 10#u8, 4#u8, 6#u8, 10#u8, 10#u8, 11#u8, 11#u8, 12#u8, 12#u8,
    0#u8, 1#u8, 2#u8, 4#u8, 5#u8, 5#u8, 6#u8, 7#u8, 7#u8, 7#u8, 8#u8, 9#u8,
    9#u8, 10#u8, 11#u8, 11#u8
    ]

/-- [frazil::tables::deeper::SMALL_HALF_CELLS_1]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_CELLS_1 : Array (Std.U64 × Std.U8) 16#usize :=
  Array.make 16#usize [
    (0#u64, 0#u8), (671121534049425#u64, 0#u8), (306392997840697#u64, 1#u8),
    (1280391818293304#u64, 0#u8), (219250636814427#u64, 0#u8),
    (24151178614474#u64, 0#u8), (1711336012443#u64, 0#u8), (78006670647#u64,
    0#u8), (2287324009#u64, 0#u8), (43144270#u64, 0#u8), (523501#u64, 1#u8),
    (4086#u64, 1#u8), (20#u64, 1#u8), (0#u64, 1#u8), (0#u64, 2#u8), (0#u64,
    2#u8)
    ]

/-- [frazil::tables::deeper::SMALL_HALF_OWN_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_OWN_2 : Array Std.U8 136#usize :=
  Array.make 136#usize [
    4#u8, 3#u8, 2#u8, 2#u8, 2#u8, 1#u8, 1#u8, 1#u8, 5#u8, 3#u8, 1#u8, 1#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    6#u8, 3#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 7#u8, 6#u8, 4#u8, 3#u8,
    2#u8, 0#u8, 0#u8, 0#u8, 6#u8, 4#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    8#u8, 7#u8, 5#u8, 3#u8, 2#u8, 1#u8, 0#u8, 0#u8, 8#u8, 5#u8, 4#u8, 2#u8,
    1#u8, 0#u8, 0#u8, 0#u8, 9#u8, 5#u8, 3#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    9#u8, 5#u8, 4#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 10#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 10#u8, 9#u8, 8#u8, 4#u8, 3#u8, 1#u8, 0#u8, 0#u8,
    11#u8, 6#u8, 4#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 8#u8, 7#u8, 5#u8, 4#u8,
    3#u8, 1#u8, 0#u8, 0#u8, 9#u8, 8#u8, 6#u8, 4#u8, 2#u8, 1#u8, 0#u8, 0#u8,
    12#u8, 11#u8, 6#u8, 4#u8, 3#u8, 0#u8, 0#u8, 0#u8, 12#u8, 11#u8, 9#u8, 8#u8,
    5#u8, 3#u8, 2#u8, 0#u8
    ]

/-- [frazil::tables::deeper::SMALL_HALF_HALVES_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_HALVES_2 : Array Std.U8 17#usize :=
  Array.make 17#usize [
    4#u8, 5#u8, 3#u8, 6#u8, 7#u8, 6#u8, 8#u8, 8#u8, 9#u8, 9#u8, 10#u8, 10#u8,
    11#u8, 8#u8, 9#u8, 12#u8, 12#u8
    ]

/-- [frazil::tables::deeper::SMALL_HALF_DEEP_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_DEEP_2 : Array Std.U8 768#usize :=
  Array.make 768#usize [
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 4#u8, 4#u8, 5#u8, 5#u8, 7#u8, 7#u8,
    8#u8, 8#u8, 10#u8, 10#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    1#u8, 1#u8, 7#u8, 7#u8, 12#u8, 12#u8, 13#u8, 13#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 6#u8, 6#u8, 7#u8, 7#u8, 10#u8, 10#u8, 11#u8, 11#u8, 13#u8,
    13#u8, 1#u8, 1#u8, 5#u8, 5#u8, 7#u8, 7#u8, 7#u8, 8#u8, 8#u8, 10#u8, 10#u8,
    10#u8, 11#u8, 11#u8, 13#u8, 13#u8, 1#u8, 1#u8, 3#u8, 3#u8, 4#u8, 4#u8,
    5#u8, 5#u8, 8#u8, 8#u8, 12#u8, 12#u8, 13#u8, 13#u8, 14#u8, 14#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 2#u8, 2#u8, 5#u8, 5#u8, 6#u8, 6#u8, 10#u8, 10#u8, 13#u8,
    13#u8, 14#u8, 14#u8, 0#u8, 1#u8, 1#u8, 2#u8, 2#u8, 5#u8, 6#u8, 6#u8, 7#u8,
    7#u8, 9#u8, 9#u8, 10#u8, 10#u8, 14#u8, 14#u8, 0#u8, 4#u8, 4#u8, 6#u8, 6#u8,
    8#u8, 8#u8, 9#u8, 9#u8, 10#u8, 12#u8, 12#u8, 14#u8, 14#u8, 15#u8, 15#u8,
    1#u8, 1#u8, 2#u8, 2#u8, 4#u8, 4#u8, 5#u8, 5#u8, 6#u8, 6#u8, 11#u8, 11#u8,
    14#u8, 14#u8, 15#u8, 15#u8, 0#u8, 0#u8, 0#u8, 0#u8, 3#u8, 3#u8, 4#u8, 4#u8,
    11#u8, 11#u8, 12#u8, 12#u8, 13#u8, 13#u8, 14#u8, 14#u8, 0#u8, 0#u8, 1#u8,
    1#u8, 2#u8, 2#u8, 3#u8, 3#u8, 5#u8, 7#u8, 7#u8, 10#u8, 15#u8, 15#u8, 16#u8,
    16#u8, 2#u8, 2#u8, 3#u8, 3#u8, 8#u8, 8#u8, 9#u8, 9#u8, 11#u8, 11#u8, 13#u8,
    13#u8, 14#u8, 14#u8, 15#u8, 15#u8, 0#u8, 0#u8, 3#u8, 3#u8, 7#u8, 7#u8,
    9#u8, 9#u8, 13#u8, 13#u8, 14#u8, 14#u8, 15#u8, 15#u8, 16#u8, 16#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 4#u8, 4#u8, 4#u8, 5#u8, 10#u8, 10#u8, 10#u8, 13#u8,
    14#u8, 14#u8, 15#u8, 15#u8, 2#u8, 2#u8, 3#u8, 3#u8, 4#u8, 7#u8, 11#u8,
    11#u8, 14#u8, 14#u8, 15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 2#u8, 2#u8,
    3#u8, 3#u8, 4#u8, 5#u8, 6#u8, 6#u8, 8#u8, 12#u8, 12#u8, 13#u8, 15#u8,
    15#u8, 17#u8, 17#u8, 0#u8, 1#u8, 1#u8, 2#u8, 2#u8, 3#u8, 3#u8, 6#u8, 6#u8,
    7#u8, 8#u8, 10#u8, 12#u8, 12#u8, 16#u8, 16#u8, 1#u8, 1#u8, 1#u8, 5#u8,
    6#u8, 6#u8, 10#u8, 11#u8, 11#u8, 12#u8, 12#u8, 13#u8, 15#u8, 15#u8, 17#u8,
    17#u8, 1#u8, 4#u8, 5#u8, 7#u8, 8#u8, 12#u8, 12#u8, 14#u8, 14#u8, 14#u8,
    15#u8, 15#u8, 17#u8, 17#u8, 18#u8, 18#u8, 2#u8, 2#u8, 3#u8, 4#u8, 5#u8,
    6#u8, 10#u8, 11#u8, 12#u8, 14#u8, 15#u8, 15#u8, 17#u8, 17#u8, 18#u8, 18#u8,
    1#u8, 3#u8, 5#u8, 6#u8, 8#u8, 9#u8, 9#u8, 10#u8, 12#u8, 13#u8, 16#u8,
    16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 3#u8, 4#u8, 6#u8, 8#u8, 9#u8, 9#u8,
    11#u8, 14#u8, 15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 2#u8,
    2#u8, 5#u8, 7#u8, 8#u8, 9#u8, 9#u8, 10#u8, 15#u8, 15#u8, 17#u8, 17#u8,
    18#u8, 18#u8, 19#u8, 19#u8, 2#u8, 2#u8, 5#u8, 7#u8, 8#u8, 11#u8, 11#u8,
    13#u8, 13#u8, 13#u8, 15#u8, 15#u8, 18#u8, 18#u8, 19#u8, 19#u8, 0#u8, 2#u8,
    2#u8, 6#u8, 6#u8, 9#u8, 9#u8, 10#u8, 14#u8, 14#u8, 15#u8, 15#u8, 16#u8,
    16#u8, 19#u8, 19#u8, 3#u8, 3#u8, 5#u8, 6#u8, 6#u8, 8#u8, 10#u8, 13#u8,
    13#u8, 13#u8, 15#u8, 15#u8, 18#u8, 18#u8, 19#u8, 19#u8, 2#u8, 2#u8, 4#u8,
    5#u8, 7#u8, 8#u8, 10#u8, 11#u8, 11#u8, 12#u8, 12#u8, 13#u8, 19#u8, 19#u8,
    20#u8, 20#u8, 2#u8, 2#u8, 4#u8, 5#u8, 8#u8, 12#u8, 12#u8, 13#u8, 16#u8,
    16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 20#u8, 20#u8, 6#u8, 6#u8, 7#u8, 9#u8,
    9#u8, 10#u8, 11#u8, 11#u8, 12#u8, 13#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8,
    18#u8, 1#u8, 2#u8, 2#u8, 7#u8, 8#u8, 10#u8, 14#u8, 14#u8, 15#u8, 15#u8,
    16#u8, 16#u8, 17#u8, 17#u8, 20#u8, 20#u8, 1#u8, 2#u8, 2#u8, 4#u8, 5#u8,
    6#u8, 6#u8, 12#u8, 16#u8, 16#u8, 17#u8, 17#u8, 18#u8, 18#u8, 21#u8, 21#u8,
    2#u8, 2#u8, 5#u8, 6#u8, 6#u8, 6#u8, 7#u8, 10#u8, 11#u8, 11#u8, 14#u8,
    14#u8, 16#u8, 16#u8, 18#u8, 18#u8, 0#u8, 1#u8, 2#u8, 2#u8, 2#u8, 6#u8,
    7#u8, 8#u8, 9#u8, 9#u8, 11#u8, 12#u8, 14#u8, 17#u8, 17#u8, 17#u8, 1#u8,
    2#u8, 3#u8, 5#u8, 6#u8, 7#u8, 10#u8, 11#u8, 13#u8, 14#u8, 18#u8, 18#u8,
    20#u8, 20#u8, 21#u8, 21#u8, 4#u8, 9#u8, 9#u8, 10#u8, 12#u8, 13#u8, 15#u8,
    15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 20#u8, 20#u8, 21#u8, 21#u8, 0#u8, 2#u8,
    2#u8, 8#u8, 9#u8, 9#u8, 11#u8, 11#u8, 15#u8, 15#u8, 18#u8, 18#u8, 19#u8,
    19#u8, 22#u8, 22#u8, 4#u8, 7#u8, 9#u8, 9#u8, 14#u8, 14#u8, 15#u8, 15#u8,
    16#u8, 16#u8, 17#u8, 17#u8, 19#u8, 19#u8, 22#u8, 22#u8, 0#u8, 4#u8, 5#u8,
    8#u8, 13#u8, 13#u8, 14#u8, 14#u8, 15#u8, 15#u8, 17#u8, 17#u8, 18#u8, 18#u8,
    19#u8, 19#u8, 3#u8, 3#u8, 13#u8, 13#u8, 14#u8, 14#u8, 17#u8, 17#u8, 18#u8,
    18#u8, 19#u8, 19#u8, 20#u8, 20#u8, 21#u8, 21#u8, 0#u8, 0#u8, 6#u8, 6#u8,
    7#u8, 7#u8, 14#u8, 14#u8, 16#u8, 16#u8, 17#u8, 17#u8, 20#u8, 20#u8, 21#u8,
    21#u8, 2#u8, 2#u8, 7#u8, 8#u8, 8#u8, 8#u8, 10#u8, 11#u8, 11#u8, 13#u8,
    15#u8, 15#u8, 18#u8, 18#u8, 23#u8, 23#u8, 1#u8, 2#u8, 2#u8, 4#u8, 5#u8,
    8#u8, 15#u8, 15#u8, 16#u8, 16#u8, 17#u8, 17#u8, 21#u8, 21#u8, 23#u8, 23#u8,
    3#u8, 3#u8, 6#u8, 6#u8, 7#u8, 8#u8, 10#u8, 12#u8, 12#u8, 13#u8, 18#u8,
    18#u8, 19#u8, 19#u8, 20#u8, 20#u8, 0#u8, 1#u8, 1#u8, 1#u8, 3#u8, 3#u8,
    8#u8, 12#u8, 14#u8, 14#u8, 17#u8, 17#u8, 18#u8, 18#u8, 23#u8, 23#u8, 1#u8,
    5#u8, 6#u8, 8#u8, 11#u8, 12#u8, 16#u8, 16#u8, 19#u8, 19#u8, 20#u8, 20#u8,
    21#u8, 21#u8, 22#u8, 22#u8, 1#u8, 5#u8, 7#u8, 8#u8, 10#u8, 11#u8, 12#u8,
    13#u8, 16#u8, 16#u8, 21#u8, 21#u8, 22#u8, 22#u8, 24#u8, 24#u8, 0#u8, 1#u8,
    2#u8, 2#u8, 3#u8, 3#u8, 3#u8, 4#u8, 5#u8, 8#u8, 9#u8, 11#u8, 13#u8, 15#u8,
    15#u8, 16#u8, 16#u8, 17#u8, 18#u8, 18#u8, 19#u8, 19#u8, 19#u8, 20#u8,
    20#u8, 21#u8, 21#u8, 21#u8, 22#u8, 23#u8, 24#u8, 24#u8
    ]

/-- [frazil::tables::deeper::SMALL_HALF_CELLS_2]
    Source: 'frazil/src/tables/deeper.rs' -/
@[global_simps, irreducible]
def _root_.frazil.tables.deeper.SMALL_HALF_CELLS_2 : Array (Std.U64 × Std.U8) 32#usize :=
  Array.make 32#usize [
    (0#u64, 0#u8), (6711651076845786391#u64, 0#u8), (3960975836354110497#u64,
    1#u8), (2266207633232026235#u64, 2#u8), (2470267664586684488#u64, 3#u8),
    (543138483648700967#u64, 4#u8), (4041461154085331236#u64, 0#u8),
    (1443678735941690706#u64, 0#u8), (445180235797383935#u64, 0#u8),
    (118504367053125633#u64, 0#u8), (27231151055089746#u64, 0#u8),
    (5401704319774855#u64, 0#u8), (924972414750766#u64, 0#u8),
    (136728773670483#u64, 0#u8), (17447138979600#u64, 0#u8),
    (1921859730626#u64, 1#u8), (182747867470#u64, 1#u8), (15000858449#u64,
    1#u8), (1062950578#u64, 1#u8), (65019435#u64, 1#u8), (3433258#u64, 1#u8),
    (156495#u64, 1#u8), (6157#u64, 2#u8), (209#u64, 2#u8), (6#u64, 2#u8),
    (0#u64, 2#u8), (0#u64, 2#u8), (0#u64, 3#u8), (0#u64, 3#u8), (0#u64, 3#u8),
    (0#u64, 4#u8), (0#u64, 5#u8)
    ]

/-- [frazil::tables::deeper::small_half]:
    Source: 'frazil/src/tables/deeper.rs' -/
def _root_.frazil.tables.deeper.small_half
  : Result (Array tables.levers.Deeper 2#usize) := do
  let s ← lift (Array.to_slice tables.deeper.SMALL_HALF_OWN_1)
  let s1 ← lift (Array.to_slice tables.deeper.SMALL_HALF_HALVES_1)
  let s2 ← lift (Array.to_slice tables.deeper.SMALL_HALF_DEEP_1)
  let s3 ← lift (Array.to_slice tables.deeper.SMALL_HALF_CELLS_1)
  let d ← tables.deeper.part s s1 s2 51#usize s3
  let s4 ← lift (Array.to_slice tables.deeper.SMALL_HALF_OWN_2)
  let s5 ← lift (Array.to_slice tables.deeper.SMALL_HALF_HALVES_2)
  let s6 ← lift (Array.to_slice tables.deeper.SMALL_HALF_DEEP_2)
  let s7 ← lift (Array.to_slice tables.deeper.SMALL_HALF_CELLS_2)
  let d1 ← tables.deeper.part s4 s5 s6 63#usize s7
  ok (Array.make 2#usize [ d, d1 ])

end frazil
