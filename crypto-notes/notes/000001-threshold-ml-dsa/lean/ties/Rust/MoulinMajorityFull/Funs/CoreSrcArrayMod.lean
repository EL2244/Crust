-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.CoreSrcArrayEquality
import Rust.MoulinMajorityFull.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [core::array::{impl core::cmp::PartialOrd<[T; N]> for [T; N]}]
    Source: 'core/src/array/mod.rs' -/
@[reducible]
def _root_.moulin_majority_full.Array.Insts.CoreCmpPartialOrdArray {T : Type} (N : Std.Usize)
  (cmpPartialOrdInst : core.cmp.PartialOrd T T) : core.cmp.PartialOrd (Array T
  N) (Array T N) := {
  partialEqInst := Array.Insts.CoreCmpPartialEqArray N
    cmpPartialOrdInst.partialEqInst
  partial_cmp := Array.Insts.CoreCmpPartialOrdArray.partial_cmp
    cmpPartialOrdInst
  lt := Array.Insts.CoreCmpPartialOrdArray.lt cmpPartialOrdInst
}

/-- Trait implementation: [core::array::{impl core::cmp::Ord for [T; N]}]
    Source: 'core/src/array/mod.rs' -/
@[reducible]
impl_def Array.Insts.CoreCmpOrd {T : Type} (N : Std.Usize) (cmpOrdInst :
  core.cmp.Ord T) : core.cmp.Ord (Array T N) := {
  eqInst := Array.Insts.CoreCmpEq N cmpOrdInst.eqInst
  partialOrdInst := Array.Insts.CoreCmpPartialOrdArray N
    cmpOrdInst.partialOrdInst
  cmp := Array.Insts.CoreCmpOrd.cmp cmpOrdInst
  max := core.cmp.Ord.max.trait_default (Array.Insts.CoreCmpOrd N cmpOrdInst)
  min := core.cmp.Ord.min.trait_default (Array.Insts.CoreCmpOrd N cmpOrdInst)
}

end moulin_majority_full
