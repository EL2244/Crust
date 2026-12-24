-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::ext::KEM_KEY]
    Source: 'moulin/unaided/src/ext.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.ext.KEM_KEY : Std.Usize := 1568#usize

/-- [moulin_unaided::ext::KEM_CIPHERTEXT]
    Source: 'moulin/unaided/src/ext.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.ext.KEM_CIPHERTEXT : Std.Usize := 1568#usize

/-- [moulin_unaided::ext::seed_of]:
    Source: 'moulin/unaided/src/ext.rs' -/
def _root_.moulin_unaided.ext.seed_of
  (bytes : Slice Std.U8) :
  Result (moulin_core.secret.Secret (Array Std.U8 64#usize))
  := do
  let a := Array.repeat 64#usize 0#u8
  let seed ←
    moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
  let (a1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s bytes
  let a2 := to_slice_mut_back s1
  ok (deref_mut_back a2)

end moulin_unaided
