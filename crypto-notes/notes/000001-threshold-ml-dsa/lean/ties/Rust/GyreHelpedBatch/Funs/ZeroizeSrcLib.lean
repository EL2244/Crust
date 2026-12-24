-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for (A, B)}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.gyre_helped.Pair.Insts.ZeroizeZeroize {A : Type} {B : Type} (ZeroizeInst :
  zeroize.Zeroize A) (ZeroizeInst1 : zeroize.Zeroize B) : zeroize.Zeroize (A ×
  B) := {
  zeroize := Pair.Insts.ZeroizeZeroize.zeroize ZeroizeInst ZeroizeInst1
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for alloc::vec::Vec<Z>}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.gyre_helped.alloc.vec.Vec.Insts.ZeroizeZeroize {Z : Type} (ZeroizeInst :
  zeroize.Zeroize Z) : zeroize.Zeroize (alloc.vec.Vec Z) := {
  zeroize := alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize ZeroizeInst
}

end gyre_helped
