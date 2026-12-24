-- Written by code/translate.sh from the crate graupel-fhe. Do not edit.
import Aeneas
import Rust.Std.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_fhe

/-- [graupel_fhe::generator::NoncePlace]
    Source: 'graupel/fhe/src/generator.rs' -/
structure generator.NoncePlace where
  ciphertext : Std.Usize
  place : Std.Usize
  coordinate : Std.Usize

/-- [graupel_fhe::kernel::portable::Portable]
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
structure kernel.portable.Portable where
  odd : alloc.vec.Vec Std.Usize
  p : Std.U32
  inverse : Std.U32
  r : Std.U32
  inverse_row : Std.U64
  twiddles : alloc.vec.Vec (Std.U32 × Std.U32)
  inverse_twiddles : alloc.vec.Vec (Std.U32 × Std.U32)
  matrices : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  inverse_matrices : alloc.vec.Vec (alloc.vec.Vec Std.U32)

/-- [graupel_fhe::kernel::portable::Terms]
    Source: 'graupel/fhe/src/kernel/portable.rs' -/
structure kernel.portable.Terms where
  first : Std.Usize
  step : Std.Usize
  «at» : Std.Usize

/-- [graupel_fhe::kernel::Tables]
    Source: 'graupel/fhe/src/kernel.rs' -/
structure kernel.Tables where
  psi : Std.U64
  omega : alloc.vec.Vec Std.U64
  twiddles : alloc.vec.Vec Std.U64
  inverse_twiddles : alloc.vec.Vec Std.U64
  forward : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  inverse : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  inverse_row : Std.U64

/-- [graupel_fhe::kernel::Kernel]
    Source: 'graupel/fhe/src/kernel.rs' -/
@[discriminant isize]
inductive kernel.Kernel where
| Portable : kernel.portable.Portable → kernel.Kernel

/-- [graupel_fhe::opening::public::PublicLimb]
    Source: 'graupel/fhe/src/opening/public.rs' -/
structure opening.public.PublicLimb where
  whole : kernel.Kernel
  rows : alloc.vec.Vec Std.Usize
  order : Array Std.U8 256#usize
  row : kernel.Kernel
  row_order : Array Std.U8 256#usize

/-- [graupel_fhe::lock::Lock]
    Source: 'graupel/fhe/src/lock.rs' -/
structure lock.Lock where
  limbs : alloc.vec.Vec opening.public.PublicLimb
  rows : alloc.vec.Vec Std.U32

/-- [graupel_fhe::lock::Centred]
    Source: 'graupel/fhe/src/lock.rs' -/
structure lock.Centred (K : Std.Usize) where
  primes : Array Std.U64 K
  terms : alloc.vec.Vec Std.U32

/-- [graupel_fhe::opening::public::PublicRing]
    Source: 'graupel/fhe/src/opening/public.rs' -/
@[reducible]
def _root_.graupel_fhe.opening.public.PublicRing := alloc.vec.Vec opening.public.PublicLimb

/-- [graupel_fhe::opening::Limb]
    Source: 'graupel/fhe/src/opening.rs' -/
structure opening.Limb where
  whole : kernel.portable.Portable
  rows : alloc.vec.Vec Std.Usize
  order : Array Std.U8 256#usize
  row : kernel.portable.Portable
  crt : Std.U64

/-- [graupel_fhe::opening::Ciphertext]
    Source: 'graupel/fhe/src/opening.rs' -/
structure opening.Ciphertext where
  c0 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  c1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)

/-- [graupel_fhe::nonce::NonceReader]
    Source: 'graupel/fhe/src/nonce.rs' -/
structure nonce.NonceReader where
  limbs : alloc.vec.Vec opening.public.PublicLimb
  weights : alloc.vec.Vec Std.U64

/-- [graupel_fhe::opening::Multipliers]
    Source: 'graupel/fhe/src/opening.rs' -/
structure opening.Multipliers where
  values : alloc.vec.Vec Std.U32
  rows : Std.Usize
  columns : Std.Usize

/-- [graupel_fhe::opening::Ring]
    Source: 'graupel/fhe/src/opening.rs' -/
@[reducible]
def _root_.graupel_fhe.opening.Ring := Array opening.Limb 6#usize

end graupel_fhe
