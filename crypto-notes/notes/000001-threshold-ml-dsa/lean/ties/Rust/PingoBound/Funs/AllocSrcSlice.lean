-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.PingoBound.Types
import Rust.PingoBound.Models
import Rust.PingoKeys.Models
import Rust.Std.Extra.SliceEnds
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Keys]

/-- Trait implementation: [alloc::slice::{impl alloc::slice::Concat<T, alloc::vec::Vec<T>> for [V]}]
    Source: 'alloc/src/slice.rs' -/
@[reducible]
def _root_.pingo.Slice.Insts.AllocSliceConcatTVec {T : Type} {V : Type} (corecloneCloneInst
  : core.clone.Clone T) (coreborrowBorrowVSliceInst : core.borrow.Borrow V
  (Slice T)) : alloc.slice.Concat (Slice V) T (alloc.vec.Vec T) := {
  concat := Slice.Insts.AllocSliceConcatTVec.concat corecloneCloneInst
    coreborrowBorrowVSliceInst
}

end pingo
