-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajority.Types
import Rust.MoulinMajority.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : Ext]

/-- [moulin_majority::suite::SOURCE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.SOURCE : Str := Rust.toStr "m/1/source"

/-- [moulin_majority::suite::KEY_HASH]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.KEY_HASH : Str := Rust.toStr "m/1/key"

/-- [moulin_majority::suite::VIEW]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.VIEW : Str := Rust.toStr "m/1/view"

/-- [moulin_majority::suite::SIGN]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.SIGN : Str := Rust.toStr "m/1/sign"

/-- [moulin_majority::suite::ECHO]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.ECHO : Str := Rust.toStr "m/1/echo"

/-- [moulin_majority::suite::SESSION]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.SESSION : Str := Rust.toStr "m/1/rid"

/-- [moulin_majority::suite::SESSION_KEY]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.SESSION_KEY : Str := Rust.toStr "m/1/run"

/-- [moulin_majority::suite::PAD]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.PAD : Str := Rust.toStr "m/1/pad"

/-- [moulin_majority::suite::VERSION]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.VERSION : Slice Std.U8 :=
  Array.to_slice
    (Array.make 10#usize [
      109#u8, 111#u8, 117#u8, 108#u8, 105#u8, 110#u8, 45#u8, 109#u8, 45#u8,
      49#u8
      ])

/-- [moulin_majority::suite::COMMITTEE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.COMMITTEE : Str := Rust.toStr "m/1/cohort"

/-- [moulin_majority::suite::IMAGE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.IMAGE : Str := Rust.toStr "m/1/image"

/-- [moulin_majority::suite::RECORD]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.RECORD : Str := Rust.toStr "m/1/record"

/-- [moulin_majority::suite::PARAMS]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.PARAMS : Result moulin_core.params.Params :=
  moulin_core.params.FIPS_SMALL

/-- [moulin_majority::suite::TASK]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.TASK : Str := Rust.toStr "m/1/task"

/-- [moulin_majority::suite::MESSAGE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.MESSAGE : Str := Rust.toStr "m/1/message"

/-- [moulin_majority::suite::OPEN_PAD]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.OPEN_PAD : Str := Rust.toStr "m/1/show pad"

/-- [moulin_majority::suite::FIELD_PAD]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.FIELD_PAD : Str := Rust.toStr "m/1/field pad"

/-- [moulin_majority::suite::DITHER]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.DITHER : Str := Rust.toStr "m/1/dither"

/-- [moulin_majority::suite::ROUND_PAD]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.ROUND_PAD : Str := Rust.toStr "m/1/round pad"

/-- [moulin_majority::suite::DQ]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.DQ : Std.Usize := 16#usize

/-- [moulin_majority::suite::D]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.D : Std.Usize := 8#usize

/-- [moulin_majority::suite::DEAL]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.DEAL : Str := Rust.toStr "m/1/deal"

/-- [moulin_majority::suite::POINT]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.POINT : Str := Rust.toStr "m/1/point"

/-- [moulin_majority::suite::SEED]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.SEED : Str := Rust.toStr "m/1/seed"

/-- [moulin_majority::suite::AUDIT]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.AUDIT : Str := Rust.toStr "m/1/audit"

/-- [moulin_majority::suite::SEALED_SEED]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.SEALED_SEED : Str := Rust.toStr "m/1/sealed seed"

/-- [moulin_majority::suite::SIGN_ECHO]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.SIGN_ECHO : Slice Std.U8 :=
  Array.to_slice (Array.make 4#usize [ 115#u8, 105#u8, 103#u8, 110#u8 ])

/-- [moulin_majority::suite::RESHARE_DQ]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.RESHARE_DQ : Std.Usize := 32#usize

/-- [moulin_majority::suite::RESHARE_D]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.RESHARE_D : Std.Usize := 16#usize

/-- [moulin_majority::suite::PAIR]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.PAIR : Str := Rust.toStr "m/1/pair"

/-- [moulin_majority::suite::TIE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.TIE : Str := Rust.toStr "m/1/tie"

/-- [moulin_majority::suite::FOR_WIDE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.FOR_WIDE : Std.U64 := 3#u64

/-- [moulin_majority::suite::DRAW]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.DRAW : Str := Rust.toStr "m/1/draw"

/-- [moulin_majority::suite::FOR_NONCE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.FOR_NONCE : Std.U64 := 1#u64

/-- [moulin_majority::suite::FOR_KEM]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.FOR_KEM : Std.U64 := 0#u64

/-- [moulin_majority::suite::FOR_BATCH]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.FOR_BATCH : Std.U64 := 2#u64

/-- [moulin_majority::suite::SEALED_DRAW]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.SEALED_DRAW : Str := Rust.toStr "m/1/sealed draw"

/-- [moulin_majority::suite::SEALED_NONCE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.SEALED_NONCE : Str := Rust.toStr "m/1/sealed nonce"

/-- [moulin_majority::suite::SEALED_SECRET]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.SEALED_SECRET : Str := Rust.toStr "m/1/sealed secret"

/-- [moulin_majority::suite::SEALED_COINS]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.SEALED_COINS : Str := Rust.toStr "m/1/sealed coins"

/-- [moulin_majority::suite::PRIVATE]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.PRIVATE : Str := Rust.toStr "m/1/private"

/-- [moulin_majority::suite::VIEW_TAG]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.suite.VIEW_TAG : Str := Rust.toStr "m/1/view tag"

/-- [moulin_majority::suite::VIEW_STREAM]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.VIEW_STREAM : Str := Rust.toStr "m/1/view stream"

/-- [moulin_majority::suite::FAILED_TAG]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.FAILED_TAG : Str := Rust.toStr "m/1/failed tag"

/-- [moulin_majority::suite::TAG_HASH]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.TAG_HASH : Str := Rust.toStr "m/1/sealed tag hash"

/-- [moulin_majority::suite::FAILED_STREAM]
    Source: 'moulin/majority/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_majority.suite.FAILED_STREAM : Str := Rust.toStr "m/1/failed stream"

end moulin_majority
