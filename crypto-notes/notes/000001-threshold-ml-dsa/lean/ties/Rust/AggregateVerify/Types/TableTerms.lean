-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::table::terms::TypeDims]
    Source: 'aggregate/verify/src/table/terms.rs' -/
structure table.terms.TypeDims where
  mu : Std.U32
  m : Std.U32
  rb : Std.U32

/-- [aggregate_verify::table::terms::Run]
    Source: 'aggregate/verify/src/table/terms.rs' -/
structure table.terms.Run where
  r0 : Std.U64
  sr : Std.U64
  c0 : Std.U64
  sc : Std.U64
  len : Std.U64

/-- [aggregate_verify::table::terms::Term]
    Source: 'aggregate/verify/src/table/terms.rs' -/
structure table.terms.Term (D : Std.Usize) where
  ty : Std.U32
  tpl : Std.U32
  run : table.terms.Run
  coef : field.E D

/-- [aggregate_verify::table::terms::Template]
    Source: 'aggregate/verify/src/table/terms.rs' -/
structure table.terms.Template (D : Std.Usize) where
  rb : Std.U32
  entries : alloc.vec.Vec (Std.U8 × Std.U8 × Std.U8 × (field.E D))

/-- [aggregate_verify::table::terms::Terms]
    Source: 'aggregate/verify/src/table/terms.rs' -/
structure table.terms.Terms (D : Std.Usize) where
  mu_max : Std.U32
  m_max : Std.U32
  lty : Std.U32
  types : alloc.vec.Vec table.terms.TypeDims
  templates : alloc.vec.Vec (table.terms.Template D)
  terms : alloc.vec.Vec (table.terms.Term D)

/-- [aggregate_verify::table::terms::Prefix]
    Source: 'aggregate/verify/src/table/terms.rs' -/
structure table.terms.Prefix (K : Type) where
  ed : Std.U64
  hw : Std.U64
  mu_max : Std.U64
  m_max : Std.U64
  lty : Std.U64
  kinds : alloc.vec.Vec K
  codes : alloc.vec.Vec (Std.U64 × (Array Std.U64 8#usize))

end aggregate_verify
