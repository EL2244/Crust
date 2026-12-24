-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::base::Check]
    Source: 'aggregate/verify/src/lib.rs' -/
@[discriminant isize]
inductive base.Check where
| Accumulator : base.Check
| AccumulatorPadding : base.Check
| DirectRow : base.Check
| EqualPoints : base.Check
| FoldOne : base.Check
| Grinding : base.Check
| InnerProof : base.Check
| Layout : base.Check
| Length : base.Check
| Level : base.Check
| Lincheck : base.Check
| MatrixClaim : base.Check
| Merkle : base.Check
| MiddleProof : base.Check
| NonceBlock : base.Check
| OpeningFinal : base.Check
| OpeningPoint : base.Check
| OpeningValue : base.Check
| RepeatedKey : base.Check
| Rows : base.Check
| Slices : base.Check
| Statement : base.Check
| StatementLength : base.Check
| SystemByte : base.Check
| TypeCode : base.Check
| UnusedCode : base.Check

/-- [aggregate_verify::base::Error]
    Source: 'aggregate/verify/src/lib.rs' -/
@[discriminant isize]
inductive base.Error where
| Encoding : base.Error
| Length : base.Error
| Check : base.Check → base.Error

/-- [aggregate_verify::base::Layout]
    Source: 'aggregate/verify/src/lib.rs' -/
structure base.Layout where
  mu : Std.Usize
  lu : Std.Usize
  nn : Std.Usize
  nb : Std.Usize
  na : Std.Usize
  mi : Std.Usize
  sl : Std.Usize
  cut : Std.U64

end aggregate_verify
