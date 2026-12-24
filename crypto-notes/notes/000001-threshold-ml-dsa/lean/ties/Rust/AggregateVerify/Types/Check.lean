-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.FormsTwoLayer
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.Layout
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::forms::two_layer::proved::{closure#1}]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.proved.closure_1 (T0 : Type) := Unit

/-- [aggregate_verify::forms::two_layer::proved::{closure}]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
def _root_.aggregate_verify.forms.two_layer.proved.closure (T0 : Type) :=
  Std.Usize × layout.Stack × Std.Usize × Slice forms.two_layer.Picked × Slice
  Std.Usize

/-- [aggregate_verify::forms::two_layer::verify_as::{closure}]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[reducible]
def _root_.aggregate_verify.forms.two_layer.verify_as.closure (T0 : Type) := header.Header

end aggregate_verify
