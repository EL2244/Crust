-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::outer::keccak_layers::Sizes]
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
structure outer.keccak_layers.Sizes where
  lu : Std.Usize
  lf : Std.Usize
  v : Std.Usize
  lb : Std.Usize
  nn : Std.Usize
  nb : Std.Usize
  na : Std.Usize

/-- Trait declaration: [aggregate_verify::outer::keccak_layers::FrontTx]
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
structure outer.keccak_layers.FrontTx (Self : Type) (F : Type) where
  read : Self → Result ((core.result.Result F base.Error) × Self)
  chal : Self → Result ((core.result.Result F base.Error) × Self)
  pow : Self → Std.U32 → Result ((core.result.Result Unit base.Error) × Self)
  read_list : Self → Std.Usize → Result ((core.result.Result (alloc.vec.Vec F)
    base.Error) × Self)

/-- [aggregate_verify::outer::keccak_layers::Src]
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
@[discriminant isize]
inductive outer.keccak_layers.Src where
| Col : Std.U32 → outer.keccak_layers.Src
| Const : Std.U64 → outer.keccak_layers.Src

/-- [aggregate_verify::outer::keccak_layers::Carried]
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
structure outer.keccak_layers.Carried (F : Type) where
  kind : Std.U8
  src : outer.keccak_layers.Src
  cc : F
  origin : Std.U8

/-- [aggregate_verify::outer::keccak_layers::Form]
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
structure outer.keccak_layers.Form (F : Type) where
  gam : Array F 25#usize
  rz : Array F 6#usize
  rho : alloc.vec.Vec F
  carried : alloc.vec.Vec (outer.keccak_layers.Carried F)
  claim : F

/-- [aggregate_verify::outer::keccak_layers::Layer]
    Source: 'aggregate/verify/src/outer/keccak_layers.rs' -/
structure outer.keccak_layers.Layer (F : Type) where
  claim : F
  eta : F
  rz : Array F 6#usize
  e : Array F 8#usize
  rt : alloc.vec.Vec F
  carried : alloc.vec.Vec (outer.keccak_layers.Carried F)
  ks : Array F 6#usize

end aggregate_verify
