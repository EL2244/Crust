import Proof.Bridge.X86.Statements
import Proof.X86.Routines.Sha3KeccakF1600X1Avx512

/-! # The statements of the permutation in vector registers -/

namespace FrodoAsm.Bridge.X86

open FrodoAsm.X86

variable {mc : List (BitVec 8)} {pc sp : BitVec 64}

theorem x1_regions_of {a : BitVec 64} (hs : FrodoAsm.separate convention mc pc sp [] [(a, 200)]) :
    x1_regions a sp pc.toNat mc.length :=
  have h := (separate_of hs).1 _ (.head _)
  ⟨h.1, h.2⟩

theorem keccak_vector_correct (hf : fits sha3_keccak_f1600_x1_avx512_mc) :
    Spec.X86.keccak_vector_correct sha3_keccak_f1600_x1_avx512_mc := fun _ _ A _ _ _ hs =>
  correct_of (post := fun z m => memory_words _ 25 m = Keccak.keccak_f A ∧ X86.high_zero z) hf hs
    (SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT _ _ _ _ _ _ (x1_regions_of hs))
    (SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE.choose_spec _ _ _ _ _ _ (x1_regions_of hs))
    fun _ _ h => ⟨gives_zero _ h.2, h.1⟩

theorem keccak_vector_safe (hf : fits sha3_keccak_f1600_x1_avx512_mc) :
    Spec.X86.keccak_vector_safe sha3_keccak_f1600_x1_avx512_mc :=
  have safe := SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE
  ⟨fun args pc sp ra => trace sha3_keccak_f1600_x1_avx512_mc pc
      (safe.choose (args.getD 0 0) (args.getD 1 0) pc.toNat sp ra), fun _ _ _ _ _ _ hs ha => by
    subst ha
    exact safe_of hf hs fun e => safe.choose_spec e _ _ _ _ _ (x1_regions_of hs)⟩

end FrodoAsm.Bridge.X86
