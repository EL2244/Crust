-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.LargeEngine.Funs
import Rust.LargeEngineKeys.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- Trait declaration: [large_engine::check::ring::Single]
    Source: 'large-engine/src/check/ring.rs' -/
structure check.ring.Single (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeZeroizeInst : zeroize.Zeroize Self

/-- Trait declaration: [large_engine::check::ring::Tensor]
    Source: 'large-engine/src/check/ring.rs' -/
structure check.ring.Tensor (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeZeroizeInst : zeroize.Zeroize Self

/-- Trait declaration: [large_engine::check::ring::Summed]
    Source: 'large-engine/src/check/ring.rs' -/
structure check.ring.Summed (Self : Type) where
  zeroizeZeroizeInst : zeroize.Zeroize Self

/-- Trait declaration: [large_engine::check::ring::Grouped]
    Source: 'large-engine/src/check/ring.rs' -/
structure check.ring.Grouped (Self : Type) where
  zeroizeZeroizeInst : zeroize.Zeroize Self

/-- Trait declaration: [large_engine::check::ring::Turned]
    Source: 'large-engine/src/check/ring.rs' -/
structure check.ring.Turned (Self : Type) where
  zeroizeZeroizeInst : zeroize.Zeroize Self

/-- Trait declaration: [large_engine::check::ring::Check]
    Source: 'large-engine/src/check/ring.rs' -/
structure check.ring.Check (Self : Type) (Self_L : Type) (Self_T : Type)
  (Self_Sum : Type) (Self_Group : Type) (Self_Turns : Type) (Self_Room : Type)
  (Self_Clause0_Clause0_Word : Type) where
  ZERO : Result Self_L
  NONE : Result Self_T
  baseHeldInst : base.Held Self Self_Clause0_Clause0_Word
  SingleInst : check.ring.Single Self_L
  TensorInst : check.ring.Tensor Self_T
  SummedInst : check.ring.Summed Self_Sum
  GroupedInst : check.ring.Grouped Self_Group
  TurnedInst : check.ring.Turned Self_Turns
  room : Result Self_Room
  plus : Self_L → Self_L → Result Self_L
  times : Self_L → Self_L → Result Self_L
  add_value : Self_L → Self_L → Std.U64 → Result Self_L
  invert : Self_L → Result Self_L
  draw_one : mldsa.keccak.Stream → Result (Self_L × mldsa.keccak.Stream)
  node : Std.Usize → Result Self_L
  is_node : Self_L → Result Bool
  read : Slice Self_Clause0_Clause0_Word → Std.Usize → Result Self_L
  write : Slice Self_Clause0_Clause0_Word → Std.Usize → Self_L → Result (Slice
    Self_Clause0_Clause0_Word)
  powers : Result Self_T
  lane : Self_T → Std.Usize → Result Self_L
  set_lane : Self_T → Std.Usize → Self_L → Result Self_T
  add_to : Self_T → Self_T → Result Self_T
  shift : Self_T → Std.Usize → Result Self_T
  sum : Result Self_Sum
  add_lanewise : Self_Sum → Self_T → Self_T → Self_Room → Result (Self_Sum ×
    Self_Room)
  add_scaled_by : Self_Sum → Self_L → Self_T → Self_Room → Result (Self_Sum ×
    Self_Room)
  take : Self_Sum → Result (Self_T × Self_Sum)
  total : Self_Sum → Result (Self_L × Self_Sum)
  add_outer : Self_T → Self_L → Array Std.U64 8#usize → Result Self_T
  group : base.Planes Self Self_Clause0_Clause0_Word → Std.Usize → Std.Usize →
    Std.Usize → Std.Usize → Std.Usize → Result Self_Group
  whole : Self_Group → Result Self_T
  point : Self_Group → Std.Usize → Result (Array Std.U64 8#usize)
  turns : Self_Group → Result Self_Turns
  product : Self_Group → Self_Turns → Self_Group → Result Self_Group
  add_group : Self_Sum → Self_L → Self_Group → Self_Room → Result (Self_Sum ×
    Self_Room)
  run : base.Planes Self Self_Clause0_Clause0_Word → Std.Usize → Std.Usize →
    Result Self_Turns
  add_run : Self_T → Self_Turns → Std.Usize → Std.Usize → Array Std.U64 8#usize
    → Result Self_T
  run_at : Self_Turns → Std.Usize → Std.Usize → Result Self_T

/-- Trait declaration: [large_engine::poly::Word]
    Source: 'large-engine/src/poly.rs' -/
structure poly.Word (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  coredefaultDefaultInst : core.default.Default Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  of : Std.U64 → Result Self
  wide : Self → Result Std.U64
  add : Self → Self → Result Self
  sub : Self → Self → Result Self
  mul : Self → Self → Result Self

/-- [large_engine::poly::eight::Lanes]
    Source: 'large-engine/src/poly/eight.rs' -/
@[reducible]
def _root_.large_engine.poly.eight.Lanes (W : Type) := Array W 8#usize

/-- [large_engine::poly::eight::Room]
    Source: 'large-engine/src/poly/eight.rs' -/
structure poly.eight.Room (W : Type) where
  out : alloc.vec.Vec (poly.eight.Lanes W)
  room : alloc.vec.Vec (poly.eight.Lanes W)

/-- [large_engine::check::ring::Scratch]
    Source: 'large-engine/src/check/ring.rs' -/
structure check.ring.Scratch (W : Type) where
  room : poly.eight.Room W
  left : Array (poly.eight.Lanes W) 256#usize
  right : Array (poly.eight.Lanes W) 256#usize

/-- [large_engine::poly::Sum]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Sum (W : Type) := Array (Array W 64#usize) 27#usize

/-- [large_engine::poly::Spread]
    Source: 'large-engine/src/poly.rs' -/
@[reducible]
def _root_.large_engine.poly.Spread (W : Type) := Array W 1088#usize

end large_engine
