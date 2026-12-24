-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.PinsPin
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::ln]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.ln (self : pins.pin.Pin) : Result Std.U8 := do
  ok self.ln

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::lc]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.lc (self : pins.pin.Pin) : Result Std.U8 := do
  ok self.lc

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::version]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.version (self : pins.pin.Pin) : Result Std.U8 := do
  ok self.version

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::system]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.system (self : pins.pin.Pin) : Result pins.pin.Which := do
  ok self.system

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::value]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.value (self : pins.pin.Pin) : Result (Slice Std.U64) := do
  ok (Array.to_slice self.value)

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::nv]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.nv (self : pins.pin.Pin) : Result Std.U32 := do
  ok self.nv

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::key]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.key (self : pins.pin.Pin) : Result (Slice Std.U64) := do
  ok (Array.to_slice self.key)

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::label]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.label (self : pins.pin.Pin) : Result Std.U64 := do
  ok self.label

/-- [aggregate_verify::pins::fields::{aggregate_verify::pins::pin::Pin}::max_words]:
    Source: 'aggregate/verify/src/pins/fields.rs' -/
def _root_.aggregate_verify.pins.fields.Pin.max_words (self : pins.pin.Pin) : Result Std.U32 := do
  ok self.max_words

end aggregate_verify
