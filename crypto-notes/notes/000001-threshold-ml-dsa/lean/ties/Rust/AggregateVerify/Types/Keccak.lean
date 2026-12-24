-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- Trait declaration: [aggregate_verify::keccak::Lanes]
    Source: 'aggregate/verify/src/keccak.rs' -/
structure keccak.Lanes (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  xor : Self → Self → Result Self
  xor5 : Self → Self → Self → Self → Self → Result Self
  rol : forall (L : Std.I32) (R : Std.I32), Self → Result Self
  chi : Self → Self → Self → Result Self
  splat : Std.U64 → Result Self

/-- [aggregate_verify::shake::Digest]
    Source: 'aggregate/verify/src/shake.rs' -/
@[reducible]
def _root_.aggregate_verify.shake.Digest (D : Std.Usize) := Array Std.U64 8#usize

/-- [aggregate_verify::shake::{aggregate_verify::shake::Digest<D>}::new::{closure}]
    Source: 'aggregate/verify/src/shake.rs' -/
@[reducible]
def _root_.aggregate_verify.shake.Digest.new.closure (D : Std.Usize) := Slice Std.U64

/-- [aggregate_verify::keccak::Path]
    Source: 'aggregate/verify/src/keccak.rs' -/
@[reducible]
def _root_.aggregate_verify.keccak.Path := Std.U8

end aggregate_verify
