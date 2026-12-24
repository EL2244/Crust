import Proof.Model.X86.Execute
import Gen.X86.Sha3KeccakF1600X1Avx512

/-! # The regions of a call of the one-state Keccak routine with AVX-512VL -/

namespace FrodoAsm.X86

/-- The regions of a call: the code of `n` bytes at `pc` and the return address at `stackpointer`
are apart from the state of 200 bytes at `a`, which the call writes. The table at `rc` need not be
apart from any of them: the routine has loaded it all when it stores. -/
structure x1_regions (a stackpointer : BitVec 64) (pc n : Nat) : Prop where
  code_out : no_overlap (BitVec.ofNat 64 pc, n) (a, 200)
  slot_out : no_overlap (stackpointer, 8) (a, 200)

end FrodoAsm.X86
