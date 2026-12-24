-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.LargeEngineKeys.Types
import Rust.Std.Extra.Cow
import Rust.Std.Extra.SliceEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- Trait implementation: [alloc::slice::{impl alloc::slice::Concat<T, alloc::vec::Vec<T>> for [V]}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.large_engine.Slice.Insts.AllocSliceConcatTVec {T : Type} {V : Type} (corecloneCloneInst
  : core.clone.Clone T) (coreborrowBorrowVSliceInst : core.borrow.Borrow V
  (Slice T)) : alloc.slice.Concat (Slice V) T (alloc.vec.Vec T) := {
  concat := Slice.Insts.AllocSliceConcatTVec.concat corecloneCloneInst
    coreborrowBorrowVSliceInst
}

/-- Trait implementation: [alloc::slice::{impl core::borrow::Borrow<[T]> for alloc::vec::Vec<T>}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.large_engine.alloc.vec.Vec.Insts.CoreBorrowBorrowSlice (T : Type) (A : Type) :
  core.borrow.Borrow (alloc.vec.Vec T) (Slice T) := {
  borrow := alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow A
}

end large_engine
