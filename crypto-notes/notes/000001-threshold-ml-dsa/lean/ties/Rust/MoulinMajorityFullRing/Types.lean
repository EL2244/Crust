-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full_ring

/-- Trait declaration: [core::ops::arith::Add]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Add (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  add : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Sub]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Sub (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  sub : Self → Rhs → Result Self_Output

/-- [moulin_majority_full::ring::integer::Held]
    Source: 'moulin/majority-full/src/ring/integer.rs' -/
@[reducible]
def _root_.moulin_majority_full_ring.ring.integer.Held := Std.I64

end moulin_majority_full_ring
