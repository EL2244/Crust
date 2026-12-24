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

/-- Trait implementation: [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a [T]> for core::slice::iter::Chunks<'a, T>}]
    Source: 'core/src/slice/iter.rs' -/
@[reducible]
impl_def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice (T :
  Type) : core.iter.traits.iterator.Iterator (core.slice.iter.Chunks T) (Slice
  T) := {
  next :=
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  step_by := core.iter.traits.iterator.Iterator.step_by.trait_default
    (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice T)
  enumerate := core.iter.traits.iterator.Iterator.enumerate.trait_default
    (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice T)
  take := core.iter.traits.iterator.Iterator.take.trait_default
    (core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice T)
}

end aggregate_verify
