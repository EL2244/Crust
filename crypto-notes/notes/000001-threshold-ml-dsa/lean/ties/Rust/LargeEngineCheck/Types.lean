-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.LargeEngine.Funs
import Rust.LargeEngineKeys.Funs
import Rust.LargeEngineRing.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::check::rows::Read]
    Source: 'large-engine/src/check/rows.rs' -/
@[discriminant isize]
inductive check.rows.Read where
| Out : check.rows.Read
| Lane : Std.Usize → check.rows.Read
| Seat : Std.Usize → Option Std.Usize → check.rows.Read
| First : Std.Usize → check.rows.Read
| Off : program.Shape → check.rows.Read
| Unit : check.rows.Read

/-- [large_engine::check::rows::Rows]
    Source: 'large-engine/src/check/rows.rs' -/
structure check.rows.Rows (B : Type) (Clause0_L : Type) (Clause0_T : Type)
  (Clause0_Sum : Type) (Clause0_Group : Type) (Clause0_Turns : Type)
  (Clause0_Room : Type) (Clause0_Clause0_Clause0_Word : Type) where
  values : alloc.vec.Vec Clause0_L
  left : alloc.vec.Vec Clause0_Group
  right : alloc.vec.Vec Clause0_Group
  weights : alloc.vec.Vec Clause0_L
  sets : alloc.vec.Vec (program.Star × Std.Usize × Clause0_L)
  reads : alloc.vec.Vec check.rows.Read
  sums : alloc.vec.Vec Clause0_Sum
  width : Std.Usize
  coins : mldsa.keccak.Stream

/-- [large_engine::check::side::Side]
    Source: 'large-engine/src/check/side.rs' -/
structure check.side.Side (B : Type) (Clause0_L : Type) (Clause0_T : Type)
  (Clause0_Sum : Type) (Clause0_Group : Type) (Clause0_Turns : Type)
  (Clause0_Room : Type) (Clause0_Clause0_Clause0_Word : Type) where
  test : Std.Usize
  me : Std.Usize
  layout : check.layout.Layout
  rows : check.rows.Rows B Clause0_L Clause0_T Clause0_Sum Clause0_Group
    Clause0_Turns Clause0_Room Clause0_Clause0_Clause0_Word
  linear : alloc.vec.Vec Clause0_T
  weights : alloc.vec.Vec (Array Std.U64 8#usize)
  z : Clause0_T
  theta : alloc.vec.Vec Clause0_T
  s : alloc.vec.Vec Clause0_T
  y : alloc.vec.Vec Clause0_T
  extra : alloc.vec.Vec (Clause0_T × Std.Usize × Clause0_L)
  first : alloc.vec.Vec Clause0_L
  kept : alloc.vec.Vec Clause0_L
  claim : Clause0_L
  room : Clause0_Room
  without : Std.U64

/-- [large_engine::check::One]
    Source: 'large-engine/src/check.rs' -/
@[discriminant isize]
inductive check.One where
| Bit :
  check.side.Side base.Bit seed_engine.k.K (Array seed_engine.k.K 8#usize)
    (Array seed_engine.k.Wide 8#usize) (Array seed_engine.k.K 8#usize) (Array
    (Array (Array Std.U64 9#usize) 8#usize) 8#usize) Unit Std.U64 →
  check.One
| Small :
  check.side.Side base.Small (Array Std.U32 256#usize) (Array (poly.eight.Lanes
    Std.U32) 256#usize) (alloc.vec.Vec (Array (poly.eight.Lanes Std.U32)
    512#usize)) (alloc.vec.Vec (poly.eight.Lanes Std.U32)) (alloc.vec.Vec
    (poly.eight.Lanes Std.U32)) (check.ring.Scratch Std.U32) Std.U32 →
  check.One
| Wide :
  check.side.Side base.Wide (Array Std.U64 256#usize) (Array (poly.eight.Lanes
    Std.U64) 256#usize) (alloc.vec.Vec (Array (poly.eight.Lanes Std.U64)
    512#usize)) (alloc.vec.Vec (poly.eight.Lanes Std.U64)) (alloc.vec.Vec
    (poly.eight.Lanes Std.U64)) (check.ring.Scratch Std.U64) Std.U64 →
  check.One
| Q :
  check.side.Side base.Q seed_engine.fq.F seed_engine.fq.F seed_engine.fq.F
    seed_engine.fq.F seed_engine.fq.F Unit Std.U32 →
  check.One

/-- [large_engine::check::Prover]
    Source: 'large-engine/src/check.rs' -/
structure check.Prover where
  sides : alloc.vec.Vec check.One

end large_engine
