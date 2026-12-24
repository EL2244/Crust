-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_fhe::dealer::residues]:
    Source: 'graupel/fhe/src/dealer.rs' -/
def _root_.graupel_keygen.graupel_fhe.dealer.residues
  (x : Slice Std.I64) (p : Std.U64) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len x
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) out
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s1 ← graupel_fhe.opening.reduce s x p
  let v2 := deref_mut_back1 s1
  ok (deref_mut_back v2)

end graupel_keygen
