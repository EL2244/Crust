-- Written by code/translate.sh from the crate glaze-proof. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_proof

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

/-- Trait declaration: [core::ops::arith::Mul]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Mul (Self : Type) (Rhs : Type) (Self_Output : Type)
  where
  mul : Self → Rhs → Result Self_Output

/-- Trait declaration: [core::ops::arith::Neg]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.Neg (Self : Type) (Self_Output : Type) where
  neg : Self → Result Self_Output

/-- Trait declaration: [core::ops::arith::AddAssign]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.AddAssign (Self : Type) (Rhs : Type) where
  add_assign : Self → Rhs → Result Self

/-- Trait declaration: [core::ops::arith::SubAssign]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.SubAssign (Self : Type) (Rhs : Type) where
  sub_assign : Self → Rhs → Result Self

/-- Trait declaration: [core::ops::arith::MulAssign]
    Source: 'core/src/ops/arith.rs' -/
structure core.ops.arith.MulAssign (Self : Type) (Rhs : Type) where
  mul_assign : Self → Rhs → Result Self

/-- [glaze_proof::field::Fp]
    Source: 'glaze/proof/src/field.rs' -/
@[reducible]
def _root_.glaze_proof.field.Fp := Std.U64

/-- [glaze_proof::hash::Hasher]
    Source: 'glaze/proof/src/hash.rs' -/
structure hash.Hasher where
  base : mldsa.keccak.Xof
  out : Std.Usize

/-- [glaze_proof::hash::Transcript]
    Source: 'glaze/proof/src/hash.rs' -/
structure hash.Transcript where
  x : mldsa.keccak.Xof

/-- [glaze_proof::lppc::Parallel]
    Source: 'glaze/proof/src/lppc.rs' -/
@[discriminant isize]
inductive lppc.Parallel where
| Digit : Std.Usize → lppc.Parallel
| Bit : Std.Usize → lppc.Parallel
| Off : Std.Usize → Std.Usize → lppc.Parallel

/-- [glaze_proof::lppc::Global]
    Source: 'glaze/proof/src/lppc.rs' -/
structure lppc.Global where
  lin : alloc.vec.Vec (Std.Usize × Std.Usize × field.Fp)
  quad : alloc.vec.Vec (Std.Usize × Std.Usize × Std.Usize × field.Fp)
  target : field.Fp

/-- [glaze_proof::lppc::System]
    Source: 'glaze/proof/src/lppc.rs' -/
structure lppc.System where
  s : Std.Usize
  rows : Std.Usize
  parallel : alloc.vec.Vec lppc.Parallel
  global : alloc.vec.Vec lppc.Global
  pairs : alloc.vec.Vec (Std.Usize × Std.Usize)

/-- [glaze_proof::poly::Interp]
    Source: 'glaze/proof/src/poly.rs' -/
structure poly.Interp where
  points : alloc.vec.Vec field.Fp
  basis : alloc.vec.Vec (alloc.vec.Vec field.Fp)
  master : alloc.vec.Vec field.Fp
  denominator : alloc.vec.Vec field.Fp

/-- [glaze_proof::lppc::Frame]
    Source: 'glaze/proof/src/lppc.rs' -/
structure lppc.Frame where
  s : Std.Usize
  lp : Std.Usize
  rows : poly.Interp
  omega : poly.Interp
  vanish : alloc.vec.Vec field.Fp
  dw : Std.Usize
  d1 : Std.Usize
  dgl : Std.Usize

/-- [glaze_proof::lppc::AtPoint]
    Source: 'glaze/proof/src/lppc.rs' -/
structure lppc.AtPoint where
  e : field.Fp
  rows : alloc.vec.Vec field.Fp
  m1 : alloc.vec.Vec field.Fp
  m2 : alloc.vec.Vec field.Fp

/-- [glaze_proof::pack::Reader]
    Source: 'glaze/proof/src/pack.rs' -/
structure pack.Reader where
  b : Slice Std.U8
  «at» : Std.Usize
  ok : Bool

/-- [glaze_proof::params::Params]
    Source: 'glaze/proof/src/params.rs' -/
structure params.Params where
  lambda : Std.U32
  hash_bytes : Std.Usize
  salt_bytes : Std.Usize
  s : Std.Usize
  lp : Std.Usize
  rho : Std.Usize
  mu : Std.Usize
  beta : Std.Usize
  log_n : Std.U32
  queries : Std.Usize
  eta : Std.Usize
  grind : Std.U32
  kappa_digits : Std.Usize

/-- [glaze_proof::relation::Layout]
    Source: 'glaze/proof/src/relation.rs' -/
structure relation.Layout where
  s : Std.Usize
  kappa_digits : Std.Usize
  slack_digits : Std.Usize
  key_digits : Std.Usize
  digits : Std.Usize
  first : Array Std.Usize 10#usize
  count : Array Std.Usize 10#usize
  rows : Std.Usize

/-- [glaze_proof::pcs::Shape]
    Source: 'glaze/proof/src/pcs.rs' -/
structure pcs.Shape where
  lp : Std.Usize
  mu : Std.Usize
  beta : Std.Usize
  degs : alloc.vec.Vec Std.Usize
  cols : alloc.vec.Vec Std.Usize
  first : alloc.vec.Vec Std.Usize
  nu : Std.Usize
  nc : Std.Usize
  nr : Std.Usize
  queries : Std.Usize
  eta : Std.Usize
  log_n : Std.U32
  lvcs : poly.Interp

/-- [glaze_proof::pcs::Hashers]
    Source: 'glaze/proof/src/pcs.rs' -/
structure pcs.Hashers where
  leaf : hash.Hasher
  node : hash.Hasher
  salt : Std.Usize

/-- [glaze_proof::pcs::View]
    Source: 'glaze/proof/src/pcs.rs' -/
structure pcs.View where
  root : Array Std.U8 64#usize
  test : Slice field.Fp
  v : Slice field.Fp
  vbar : Slice field.Fp
  cols : Slice field.Fp
  salts : Slice Std.U8
  nodes : Slice (Array Std.U8 64#usize)

/-- [glaze_proof::proof::Refusal]
    Source: 'glaze/proof/src/proof.rs' -/
@[discriminant isize]
inductive proof.Refusal where
| Malformed : proof.Refusal
| Block : proof.Refusal
| Grind : proof.Refusal
| Opening : proof.Refusal
| Relation : proof.Refusal

/-- [glaze_proof::relation::Unfit]
    Source: 'glaze/proof/src/relation.rs' -/
@[discriminant isize]
inductive relation.Unfit where
| Range : relation.Unfit
| Index : relation.Unfit
| Shell : relation.Unfit
| Pad : relation.Unfit
| Cut : relation.Unfit
| Slack : relation.Unfit

/-- [glaze_proof::proof::Fail]
    Source: 'glaze/proof/src/proof.rs' -/
@[discriminant isize]
inductive proof.Fail where
| Unfit : relation.Unfit → proof.Fail
| Leaf : proof.Fail
| Malformed : proof.Fail

/-- [glaze_proof::proof::Setup]
    Source: 'glaze/proof/src/proof.rs' -/
structure proof.Setup where
  p : params.Params
  layout : relation.Layout
  frame : lppc.Frame
  shape : pcs.Shape

/-- [glaze_proof::relation::Pre]
    Source: 'glaze/proof/src/relation.rs' -/
structure relation.Pre where
  a : Array Std.I32 257#usize
  kappa : Array Std.I32 128#usize
  index : Std.U8
  index_top : Std.U8
  e : field.Fp
  mu : Array field.Fp 4#usize

/-- [glaze_proof::relation::Statement]
    Source: 'glaze/proof/src/relation.rs' -/
structure relation.Statement where
  party : Slice Std.U8
  content : Slice Std.U8
  attempt : Std.U64
  challenge : Array Std.I8 256#usize
  rotation : Slice Std.I16
  shifts : Array Std.U8 2#usize
  low : Array Std.U32 63#usize
  high : Array Std.U32 63#usize
  link_challenge : Array field.Fp 4#usize
  sent : field.Fp
  links : Array field.Fp 4#usize
  b_scaled : Std.U64
  half_b2 : field.Fp
  multiplier : Std.U64
  block_context : Slice Std.U8
  block : Array Std.U8 64#usize
  opened : Slice field.Fp

/-- [glaze_proof::proof::Message]
    Source: 'glaze/proof/src/proof.rs' -/
structure proof.Message where
  root : Array Std.U8 64#usize
  test : alloc.vec.Vec field.Fp
  post : alloc.vec.Vec field.Fp
  q1 : alloc.vec.Vec (alloc.vec.Vec field.Fp)
  q2 : alloc.vec.Vec (alloc.vec.Vec field.Fp)
  v : alloc.vec.Vec field.Fp
  vbar : alloc.vec.Vec field.Fp
  nonce : Std.U64
  cols : alloc.vec.Vec field.Fp
  salts : alloc.vec.Vec Std.U8
  nodes : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [glaze_proof::relation::DigitPlan]
    Source: 'glaze/proof/src/relation.rs' -/
structure relation.DigitPlan where
  norm : Std.Usize
  low : Std.Usize
  high : Std.Usize
  sigma : Std.Usize
  pad_low : Std.Usize
  pad_high : Std.Usize
  n1 : Std.Usize
  n0 : Std.Usize
  slack : Std.Usize

end glaze_proof
