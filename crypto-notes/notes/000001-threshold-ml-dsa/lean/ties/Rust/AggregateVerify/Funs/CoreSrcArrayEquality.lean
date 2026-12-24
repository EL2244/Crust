-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- Trait implementation: [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T; N]}]
    Source: 'core/src/array/equality.rs' -/
@[reducible]
def _root_.aggregate_verify.Array.Insts.CoreCmpPartialEqArray {T : Type} {U : Type} (N : Std.Usize)
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Array T N)
  (Array U N) := {
  eq := core.array.equality.PartialEqArray.eq cmpPartialEqInst
  ne := core.array.equality.PartialEqArray.ne cmpPartialEqInst
}

/-- Trait implementation: [core::array::equality::{impl core::cmp::Eq for [T; N]}]
    Source: 'core/src/array/equality.rs' -/
@[reducible]
impl_def Array.Insts.CoreCmpEq {T : Type} (N : Std.Usize) (cmpEqInst :
  core.cmp.Eq T) : core.cmp.Eq (Array T N) := {
  partialEqInst := Array.Insts.CoreCmpPartialEqArray N cmpEqInst.partialEqInst
  assert_fields_are_eq := core.cmp.Eq.assert_fields_are_eq.trait_default
    (Array.Insts.CoreCmpEq N cmpEqInst)
}

end aggregate_verify
