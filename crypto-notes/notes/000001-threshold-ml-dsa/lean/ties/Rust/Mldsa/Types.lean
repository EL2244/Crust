-- Written by code/translate.sh from the crate mldsa. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace mldsa

/-- [mldsa::params::Params]
    Source: 'common/mldsa/src/params.rs' -/
structure params.Params where
  k : Std.Usize
  l : Std.Usize
  eta : Std.U32
  tau : Std.Usize
  beta : Std.U32
  gamma1 : Std.U32
  gamma2 : Std.U32
  omega : Std.Usize
  hash : Std.Usize
  eta_bits : Std.U32
  z_bits : Std.U32
  w_bits : Std.U32
  cells : Std.U32
  cell_inverse : Std.U64

/-- [mldsa::params::Set]
    Source: 'common/mldsa/src/params.rs' -/
@[discriminant isize]
inductive params.Set where
| MlDsa44 : params.Set
| MlDsa65 : params.Set
| MlDsa87 : params.Set

/-- [mldsa::encode::SecretParts]
    Source: 'common/mldsa/src/encode.rs' -/
structure encode.SecretParts where
  rho : Array Std.U8 32#usize
  key : Array Std.U8 32#usize
  tr : Array Std.U8 64#usize
  s1 : Array (Array Std.U32 256#usize) 7#usize
  s2 : Array (Array Std.U32 256#usize) 8#usize
  t0 : Array (Array Std.U32 256#usize) 8#usize

/-- [mldsa::keccak::Stream]
    Source: 'common/mldsa/src/keccak.rs' -/
structure keccak.Stream where
  state : Array Std.U64 25#usize
  rate : Std.Usize
  rounds : Std.Usize
  pos : Std.Usize

/-- [mldsa::keccak::Xof]
    Source: 'common/mldsa/src/keccak.rs' -/
structure keccak.Xof where
  state : Array Std.U64 25#usize
  rate : Std.Usize
  rounds : Std.Usize
  suffix : Std.U8
  pos : Std.Usize

/-- [mldsa::ring::Matrix]
    Source: 'common/mldsa/src/ring.rs' -/
structure ring.Matrix where
  k : Std.Usize
  l : Std.Usize
  rows : Array (Array (Array Std.U32 256#usize) 7#usize) 8#usize

/-- [mldsa::wipe::StackWipe]
    Source: 'common/mldsa/src/wipe.rs' -/
@[reducible]
def _root_.mldsa.wipe.StackWipe (N : Std.Usize) := Unit

/-- [mldsa::sign::SigningKey]
    Source: 'common/mldsa/src/sign.rs' -/
structure sign.SigningKey where
  set : params.Set
  a : ring.Matrix
  parts : encode.SecretParts

/-- [mldsa::verify::PublicKey]
    Source: 'common/mldsa/src/verify.rs' -/
structure verify.PublicKey where
  set : params.Set
  a : ring.Matrix
  t1_hat : Array (Array Std.U32 256#usize) 8#usize
  tr : Array Std.U8 64#usize

end mldsa
