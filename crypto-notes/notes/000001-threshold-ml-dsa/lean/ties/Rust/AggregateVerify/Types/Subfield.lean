-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Clmul
import Rust.AggregateVerify.Types.CoreSrcOpsArith
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::subfield::S2]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.S2 := Array Std.U64 2#usize

/-- [aggregate_verify::subfield::Wide2]
    Source: 'aggregate/verify/src/subfield.rs' -/
@[reducible]
def _root_.aggregate_verify.subfield.Wide2 := Array clmul.imp.V 3#usize

/-- Trait declaration: [aggregate_verify::subfield::Fe]
    Source: 'aggregate/verify/src/subfield.rs' -/
structure subfield.Fe (Self : Type) where
  ZERO : Result Self
  ONE : Result Self
  ED : Result Std.Usize
  coremarkerCopyInst : core.marker.Copy Self
  corecmpPartialEqInst : core.cmp.PartialEq Self Self
  corefmtDebugInst : core.fmt.Debug Self
  coreopsarithAddInst : core.ops.arith.Add Self Self Self
  coreopsarithAddAssignInst : core.ops.arith.AddAssign Self Self
  coreopsarithMulInst : core.ops.arith.Mul Self Self Self
  sq : Self → Result Self
  from_words : Slice Std.U64 → Result Self
  coord : Self → Std.Usize → Result Std.U64
  mul_k : Self → Std.U64 → Result Self

end aggregate_verify
