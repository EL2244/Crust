import Challenge
import Proof.Model.Memory

/-!
# The variants of the x86-64 claims

The statement, the counts and the frame of each variant, written again. `Caller.lean` has what the
two forms of `Spec/Call.lean` give a caller, and `X86Instances.lean` the statements of
`Spec/X86Statements.lean`.
-/

namespace FrodoAsm.Witness.X86Claims

open FrodoAsm.X86 Spec.X86 Frodo Challenge.X86

theorem of_sample_correct_safe (h : FRODO_SAMPLE_SUBROUTINE_CORRECT ∧ FRODO_SAMPLE_SUBROUTINE_SAFE) :
    sample_correct frodo_sample_mc ∧
      sample_safe frodo_sample_mc := h

theorem of_aes_as_aesni (h : FRODO_AES_AS_AESNI_SUBROUTINE_CORRECT ∧ FRODO_AES_AS_AESNI_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_as_aesni_mc (fun n K => is_as n (aes_entry K) 0 n) (fun _ => True) ∧
      aes_safe frodo_aes_as_aesni_mc := h

theorem of_aes_as_vaes (h : FRODO_AES_AS_VAES_SUBROUTINE_CORRECT ∧ FRODO_AES_AS_VAES_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_as_vaes_mc (fun n K => is_as n (aes_entry K) 0 n) (fun _ => True) ∧
      aes_safe frodo_aes_as_vaes_mc := h

theorem of_aes_as_vl (h : FRODO_AES_AS_VL_SUBROUTINE_CORRECT ∧ FRODO_AES_AS_VL_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_as_vl_mc (fun n K => is_as n (aes_entry K) 0 n) high_zero ∧
      aes_safe frodo_aes_as_vl_mc := h

theorem of_aes_as_vnni (h : FRODO_AES_AS_VNNI_SUBROUTINE_CORRECT ∧ FRODO_AES_AS_VNNI_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_as_vnni_mc (fun n K => is_as n (aes_entry K) 0 n) high_zero ∧
      aes_safe frodo_aes_as_vnni_mc := h

theorem of_aes_as_wino (h : FRODO_AES_AS_WINO_SUBROUTINE_CORRECT ∧ FRODO_AES_AS_WINO_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_as_wino_mc (fun n K => is_as n (aes_entry K) 0 n) high_zero ∧
      aes_safe frodo_aes_as_wino_mc := h

theorem of_aes_sa_aesni (h : FRODO_AES_SA_AESNI_SUBROUTINE_CORRECT ∧ FRODO_AES_SA_AESNI_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_sa_aesni_mc (fun n K => is_sa false n (aes_entry K)) (fun _ => True) ∧
      aes_safe frodo_aes_sa_aesni_mc := h

theorem of_aes_sa_vaes (h : FRODO_AES_SA_VAES_SUBROUTINE_CORRECT ∧ FRODO_AES_SA_VAES_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_sa_vaes_mc (fun n K => is_sa false n (aes_entry K)) (fun _ => True) ∧
      aes_safe frodo_aes_sa_vaes_mc := h

theorem of_aes_sa_vl (h : FRODO_AES_SA_VL_SUBROUTINE_CORRECT ∧ FRODO_AES_SA_VL_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_sa_vl_mc (fun n K => is_sa false n (aes_entry K)) high_zero ∧
      aes_safe frodo_aes_sa_vl_mc := h

theorem of_aes_sa_vnni (h : FRODO_AES_SA_VNNI_SUBROUTINE_CORRECT ∧ FRODO_AES_SA_VNNI_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_sa_vnni_mc (fun n K => is_sa false n (aes_entry K)) high_zero ∧
      aes_safe frodo_aes_sa_vnni_mc := h

theorem of_aes_sa_wino (h : FRODO_AES_SA_WINO_SUBROUTINE_CORRECT ∧ FRODO_AES_SA_WINO_SUBROUTINE_SAFE) :
    aes_correct frodo_aes_sa_wino_mc (fun n K => is_sa false n (aes_entry K)) high_zero ∧
      aes_safe frodo_aes_sa_wino_mc := h

theorem of_rows_as_avx2 (h : FRODO_ROWS_AS_AVX2_SUBROUTINE_CORRECT ∧ FRODO_ROWS_AS_AVX2_SUBROUTINE_SAFE) :
    rows_as_correct frodo_rows_as_avx2_mc (fun _ => True) ∧
      rows_as_safe frodo_rows_as_avx2_mc := h

theorem of_rows_as_vl (h : FRODO_ROWS_AS_VL_SUBROUTINE_CORRECT ∧ FRODO_ROWS_AS_VL_SUBROUTINE_SAFE) :
    rows_as_correct frodo_rows_as_vl_mc high_zero ∧
      rows_as_safe frodo_rows_as_vl_mc := h

theorem of_rows_as_vnni (h : FRODO_ROWS_AS_VNNI_SUBROUTINE_CORRECT ∧ FRODO_ROWS_AS_VNNI_SUBROUTINE_SAFE) :
    rows_as_correct frodo_rows_as_vnni_mc high_zero ∧
      rows_as_safe frodo_rows_as_vnni_mc := h

theorem of_rows_sa_avx2 (h : FRODO_ROWS_SA_AVX2_SUBROUTINE_CORRECT ∧ FRODO_ROWS_SA_AVX2_SUBROUTINE_SAFE) :
    rows_sa_correct frodo_rows_sa_avx2_mc 4 (fun _ => True) ∧
      rows_sa_safe frodo_rows_sa_avx2_mc 4 := h

theorem of_rows_sa_vl (h : FRODO_ROWS_SA_VL_SUBROUTINE_CORRECT ∧ FRODO_ROWS_SA_VL_SUBROUTINE_SAFE) :
    rows_sa_correct frodo_rows_sa_vl_mc 8 high_zero ∧
      rows_sa_safe frodo_rows_sa_vl_mc 8 := h

theorem of_rows_sa_vnni (h : FRODO_ROWS_SA_VNNI_SUBROUTINE_CORRECT ∧ FRODO_ROWS_SA_VNNI_SUBROUTINE_SAFE) :
    rows_sa_correct frodo_rows_sa_vnni_mc 8 high_zero ∧
      rows_sa_safe frodo_rows_sa_vnni_mc 8 := h

theorem of_shake_rows4_avx2 (h : FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CORRECT ∧ FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_SAFE) :
    shake_rows_correct frodo_shake_rows4_avx2_mc 4 1696 (fun _ => True) ∧
      shake_rows_safe frodo_shake_rows4_avx2_mc 4 1696 := h

theorem of_shake_rows4_vl (h : FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CORRECT ∧ FRODO_SHAKE_ROWS4_VL_SUBROUTINE_SAFE) :
    shake_rows_correct frodo_shake_rows4_vl_mc 4 0 high_zero ∧
      shake_rows_safe frodo_shake_rows4_vl_mc 4 0 := h

theorem of_shake_rows8_correct_safe (h : FRODO_SHAKE_ROWS8_SUBROUTINE_CORRECT ∧ FRODO_SHAKE_ROWS8_SUBROUTINE_SAFE) :
    shake_rows_correct frodo_shake_rows8_mc 8 0 high_zero ∧
      shake_rows_safe frodo_shake_rows8_mc 8 0 := h

theorem of_sponge2_correct_safe (h : FRODO_SPONGE2_SUBROUTINE_CORRECT ∧ FRODO_SPONGE2_SUBROUTINE_SAFE) :
    sponge2_correct frodo_sponge2_mc ∧
      sponge2_safe frodo_sponge2_mc := h

theorem of_keccak_f1600_x1_scalar
    (h : SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT ∧ SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE) :
    keccak_correct sha3_keccak_f1600_x1_scalar_mc ∧
      keccak_safe sha3_keccak_f1600_x1_scalar_mc := h

theorem of_keccak_f1600_x2_avx2
    (h : SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CORRECT ∧ SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_SAFE) :
    keccak_pair_correct sha3_keccak_f1600_x2_avx2_mc ∧
      keccak_pair_safe sha3_keccak_f1600_x2_avx2_mc := h

theorem of_keccak_f1600_x1_avx512
    (h : SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT ∧ SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE) :
    keccak_vector_correct sha3_keccak_f1600_x1_avx512_mc ∧
      keccak_vector_safe sha3_keccak_f1600_x1_avx512_mc := h

end FrodoAsm.Witness.X86Claims
