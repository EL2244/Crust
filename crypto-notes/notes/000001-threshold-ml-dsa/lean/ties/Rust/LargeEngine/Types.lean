-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.SeedEngine.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

/-- [large_engine::base::Ring]
    Source: 'large-engine/src/base.rs' -/
@[discriminant isize]
inductive base.Ring where
| Bit : base.Ring
| Small : base.Ring
| Wide : base.Ring
| Q : base.Ring
| Huge : base.Ring

/-- Trait declaration: [large_engine::base::Base]
    Source: 'large-engine/src/base.rs' -/
structure base.Base (Self : Type) (Self_Word : Type) where
  RING : Result base.Ring
  BLOCK : Result Std.Usize
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self_Word
  corecmpPartialEqInst : core.cmp.PartialEq Self_Word Self_Word
  corefmtDebugInst : core.fmt.Debug Self_Word
  words : Std.Usize → Result Std.Usize
  add : Std.U64 → Std.U64 → Result Std.U64
  neg : Std.U64 → Result Std.U64
  mul : Std.U64 → Std.U64 → Result Std.U64
  unit : Std.U64 → Result Bool
  inverse : Std.U64 → Result Std.U64
  of : Std.U64 → Result Std.U64
  add_scaled : Slice Self_Word → Slice Self_Word → Std.U64 → Result (Slice
    Self_Word)
  add_product : Slice Self_Word → Slice Self_Word → Slice Self_Word → Result
    (Slice Self_Word)
  add_rows : Slice Self_Word → ((Slice Std.U64) × (Slice Std.U64)) → Slice
    Self_Word → Result (Slice Self_Word)
  add_high : Slice Self_Word → ((Slice Std.U64) × (Slice Std.U64)) → Slice
    Self_Word → Result (Slice Self_Word)
  high : Slice Self_Word → Std.Usize → Result Std.U64
  put_high : Slice Self_Word → Std.Usize → Std.U64 → Result (Slice Self_Word)
  fill : Slice Self_Word → Std.Usize → Std.U64 → Result (Slice Self_Word)
  add_lanes : Slice Self_Word → Std.Usize → Slice Self_Word → Std.Usize →
    Std.Usize → Result (Slice Self_Word)
  word : Slice Self_Word → Std.Usize → Result Std.U64
  add_bits : Slice Self_Word → Std.Usize → Slice Std.U64 → Std.Usize →
    Std.Usize → Result (Slice Self_Word)
  get : Slice Self_Word → Std.Usize → Result Std.U64
  put : Slice Self_Word → Std.Usize → Std.U64 → Result (Slice Self_Word)
  draw : mldsa.keccak.Stream → Slice Self_Word → Std.Usize → Std.Usize → Result
    (mldsa.keccak.Stream × (Slice Self_Word))
  encode : alloc.vec.Vec Std.U8 → Slice Self_Word → Std.Usize → Std.Usize →
    Result (alloc.vec.Vec Std.U8)
  decode : Slice Std.U8 → Slice Self_Word → Std.Usize → Std.Usize → Result
    ((core.result.Result Unit seed_engine.Abort) × (Slice Self_Word))

/-- [large_engine::base::Bit]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Bit := Unit

/-- [large_engine::base::Small]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Small := Unit

/-- [large_engine::base::Wide]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Wide := Unit

/-- [large_engine::base::Q]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Q := Unit

/-- [large_engine::base::Huge]
    Source: 'large-engine/src/base.rs' -/
@[reducible]
def _root_.large_engine.base.Huge := Unit

/-- [large_engine::base::Planes]
    Source: 'large-engine/src/base.rs' -/
structure base.Planes (B : Type) (Clause0_Word : Type) where
  planes : Std.Usize
  count : Std.Usize
  data : alloc.vec.Vec Clause0_Word

/-- [large_engine::base::Matrix]
    Source: 'large-engine/src/base.rs' -/
structure base.Matrix where
  rows : Std.Usize
  cols : Std.Usize
  «at» : alloc.vec.Vec Std.U64
  high : alloc.vec.Vec Std.U64

/-- [large_engine::base::Data]
    Source: 'large-engine/src/base.rs' -/
@[discriminant isize]
inductive base.Data where
| None : base.Data
| Bit : base.Planes base.Bit Std.U64 → base.Data
| Small : base.Planes base.Small Std.U32 → base.Data
| Wide : base.Planes base.Wide Std.U64 → base.Data
| Q : base.Planes base.Q Std.U32 → base.Data
| Huge : base.Planes base.Huge Std.U128 → base.Data

/-- Trait declaration: [large_engine::base::Held]
    Source: 'large-engine/src/base.rs' -/
structure base.Held (Self : Type) (Self_Clause0_Word : Type) where
  BaseInst : base.Base Self Self_Clause0_Word
  view : base.Data → Result (Option (base.Planes Self Self_Clause0_Word))
  hold : base.Planes Self Self_Clause0_Word → Result base.Data

/-- [large_engine::points::Terms]
    Source: 'large-engine/src/points.rs' -/
structure points.Terms where
  n : Std.Usize
  f : Std.Usize
  slots : Std.Usize
  base : Std.Usize
  numbers : Array Std.U8 256#usize

/-- [large_engine::text::Text]
    Source: 'large-engine/src/text.rs' -/
structure text.Text where
  words : alloc.vec.Vec Std.U64
  len : Std.Usize
  «at» : Std.Usize

end large_engine
