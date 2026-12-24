import Solution
import Witness.X86Calls

/-!
# A run for each x86-64 theorem

Each theorem here has the name of a theorem of `Solution.lean`, and follows from it by a call that
meets all its hypotheses (`Witness/X86Calls.lean`). `tools/Runs.lean` checks that every claim is
here.
-/

namespace FrodoAsm.Witness.Runs.X86

open FrodoAsm.X86 Spec.X86 X86Calls

theorem FRODO_SAMPLE_SUBROUTINE_CORRECT :
    sample_runs frodo_sample_mc :=
  sample_runs_of Solution.X86.FRODO_SAMPLE_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_SAMPLE_SUBROUTINE_SAFE :
    sample_quiet frodo_sample_mc :=
  sample_quiet_of Solution.X86.FRODO_SAMPLE_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_AS_AESNI_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_as_aesni_mc aes_as_product fun _ => True :=
  aes_runs_of Solution.X86.FRODO_AES_AS_AESNI_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_AS_AESNI_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_as_aesni_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_AS_AESNI_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_AS_VAES_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_as_vaes_mc aes_as_product fun _ => True :=
  aes_runs_of Solution.X86.FRODO_AES_AS_VAES_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_AS_VAES_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_as_vaes_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_AS_VAES_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_AS_VL_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_as_vl_mc aes_as_product high_zero :=
  aes_runs_of Solution.X86.FRODO_AES_AS_VL_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_AS_VL_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_as_vl_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_AS_VL_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_AS_VNNI_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_as_vnni_mc aes_as_product high_zero :=
  aes_runs_of Solution.X86.FRODO_AES_AS_VNNI_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_AS_VNNI_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_as_vnni_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_AS_VNNI_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_AS_WINO_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_as_wino_mc aes_as_product high_zero :=
  aes_runs_of Solution.X86.FRODO_AES_AS_WINO_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_AS_WINO_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_as_wino_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_AS_WINO_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_SA_AESNI_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_sa_aesni_mc aes_sa_product fun _ => True :=
  aes_runs_of Solution.X86.FRODO_AES_SA_AESNI_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_SA_AESNI_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_sa_aesni_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_SA_AESNI_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_SA_VAES_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_sa_vaes_mc aes_sa_product fun _ => True :=
  aes_runs_of Solution.X86.FRODO_AES_SA_VAES_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_SA_VAES_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_sa_vaes_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_SA_VAES_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_SA_VL_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_sa_vl_mc aes_sa_product high_zero :=
  aes_runs_of Solution.X86.FRODO_AES_SA_VL_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_SA_VL_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_sa_vl_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_SA_VL_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_SA_VNNI_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_sa_vnni_mc aes_sa_product high_zero :=
  aes_runs_of Solution.X86.FRODO_AES_SA_VNNI_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_SA_VNNI_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_sa_vnni_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_SA_VNNI_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_AES_SA_WINO_SUBROUTINE_CORRECT :
    aes_runs frodo_aes_sa_wino_mc aes_sa_product high_zero :=
  aes_runs_of Solution.X86.FRODO_AES_SA_WINO_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_AES_SA_WINO_SUBROUTINE_SAFE :
    aes_quiet frodo_aes_sa_wino_mc :=
  aes_quiet_of Solution.X86.FRODO_AES_SA_WINO_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_ROWS_AS_AVX2_SUBROUTINE_CORRECT :
    rows_as_runs frodo_rows_as_avx2_mc fun _ => True :=
  rows_as_runs_of Solution.X86.FRODO_ROWS_AS_AVX2_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_ROWS_AS_AVX2_SUBROUTINE_SAFE :
    rows_as_quiet frodo_rows_as_avx2_mc :=
  rows_as_quiet_of Solution.X86.FRODO_ROWS_AS_AVX2_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_ROWS_AS_VL_SUBROUTINE_CORRECT :
    rows_as_runs frodo_rows_as_vl_mc high_zero :=
  rows_as_runs_of Solution.X86.FRODO_ROWS_AS_VL_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_ROWS_AS_VL_SUBROUTINE_SAFE :
    rows_as_quiet frodo_rows_as_vl_mc :=
  rows_as_quiet_of Solution.X86.FRODO_ROWS_AS_VL_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_ROWS_AS_VNNI_SUBROUTINE_CORRECT :
    rows_as_runs frodo_rows_as_vnni_mc high_zero :=
  rows_as_runs_of Solution.X86.FRODO_ROWS_AS_VNNI_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_ROWS_AS_VNNI_SUBROUTINE_SAFE :
    rows_as_quiet frodo_rows_as_vnni_mc :=
  rows_as_quiet_of Solution.X86.FRODO_ROWS_AS_VNNI_SUBROUTINE_SAFE (by decide +kernel)

theorem FRODO_ROWS_SA_AVX2_SUBROUTINE_CORRECT :
    rows_sa_runs frodo_rows_sa_avx2_mc 4 fun _ => True :=
  rows_sa_runs_of Solution.X86.FRODO_ROWS_SA_AVX2_SUBROUTINE_CORRECT (by decide +kernel)
    (by decide)

theorem FRODO_ROWS_SA_AVX2_SUBROUTINE_SAFE :
    rows_sa_quiet frodo_rows_sa_avx2_mc 4 :=
  rows_sa_quiet_of Solution.X86.FRODO_ROWS_SA_AVX2_SUBROUTINE_SAFE (by decide +kernel)
    (by decide)

theorem FRODO_ROWS_SA_VL_SUBROUTINE_CORRECT :
    rows_sa_runs frodo_rows_sa_vl_mc 8 high_zero :=
  rows_sa_runs_of Solution.X86.FRODO_ROWS_SA_VL_SUBROUTINE_CORRECT (by decide +kernel)
    (by decide)

theorem FRODO_ROWS_SA_VL_SUBROUTINE_SAFE :
    rows_sa_quiet frodo_rows_sa_vl_mc 8 :=
  rows_sa_quiet_of Solution.X86.FRODO_ROWS_SA_VL_SUBROUTINE_SAFE (by decide +kernel)
    (by decide)

theorem FRODO_ROWS_SA_VNNI_SUBROUTINE_CORRECT :
    rows_sa_runs frodo_rows_sa_vnni_mc 8 high_zero :=
  rows_sa_runs_of Solution.X86.FRODO_ROWS_SA_VNNI_SUBROUTINE_CORRECT (by decide +kernel)
    (by decide)

theorem FRODO_ROWS_SA_VNNI_SUBROUTINE_SAFE :
    rows_sa_quiet frodo_rows_sa_vnni_mc 8 :=
  rows_sa_quiet_of Solution.X86.FRODO_ROWS_SA_VNNI_SUBROUTINE_SAFE (by decide +kernel)
    (by decide)

theorem FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CORRECT :
    shake_rows_runs frodo_shake_rows4_avx2_mc 4 1696 fun _ => True :=
  shake_rows_runs_of Solution.X86.FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CORRECT (by decide +kernel)
    (by decide)

theorem FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_SAFE :
    shake_rows_quiet frodo_shake_rows4_avx2_mc 4 1696 :=
  shake_rows_quiet_of Solution.X86.FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_SAFE (by decide +kernel)
    (by decide)

theorem FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CORRECT :
    shake_rows_runs frodo_shake_rows4_vl_mc 4 0 high_zero :=
  shake_rows_runs_of Solution.X86.FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CORRECT (by decide +kernel)
    (by decide)

theorem FRODO_SHAKE_ROWS4_VL_SUBROUTINE_SAFE :
    shake_rows_quiet frodo_shake_rows4_vl_mc 4 0 :=
  shake_rows_quiet_of Solution.X86.FRODO_SHAKE_ROWS4_VL_SUBROUTINE_SAFE (by decide +kernel)
    (by decide)

theorem FRODO_SHAKE_ROWS8_SUBROUTINE_CORRECT :
    shake_rows_runs frodo_shake_rows8_mc 8 0 high_zero :=
  shake_rows_runs_of Solution.X86.FRODO_SHAKE_ROWS8_SUBROUTINE_CORRECT (by decide +kernel)
    (by decide)

theorem FRODO_SHAKE_ROWS8_SUBROUTINE_SAFE :
    shake_rows_quiet frodo_shake_rows8_mc 8 0 :=
  shake_rows_quiet_of Solution.X86.FRODO_SHAKE_ROWS8_SUBROUTINE_SAFE (by decide +kernel)
    (by decide)

theorem FRODO_SPONGE2_SUBROUTINE_CORRECT :
    sponge2_runs frodo_sponge2_mc :=
  sponge2_runs_of Solution.X86.FRODO_SPONGE2_SUBROUTINE_CORRECT (by decide +kernel)

theorem FRODO_SPONGE2_SUBROUTINE_SAFE :
    sponge2_quiet frodo_sponge2_mc :=
  sponge2_quiet_of Solution.X86.FRODO_SPONGE2_SUBROUTINE_SAFE (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT :
    keccak_runs sha3_keccak_f1600_x1_scalar_mc :=
  keccak_runs_of Solution.X86.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE :
    keccak_quiet sha3_keccak_f1600_x1_scalar_mc :=
  keccak_quiet_of Solution.X86.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE (by decide +kernel)

theorem SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CORRECT :
    keccak_pair_runs sha3_keccak_f1600_x2_avx2_mc :=
  keccak_pair_runs_of Solution.X86.SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CORRECT (by decide +kernel)

theorem SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_SAFE :
    keccak_pair_quiet sha3_keccak_f1600_x2_avx2_mc :=
  keccak_pair_quiet_of Solution.X86.SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_SAFE (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT :
    keccak_vector_runs sha3_keccak_f1600_x1_avx512_mc :=
  keccak_vector_runs_of Solution.X86.SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT
    (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE :
    keccak_vector_quiet sha3_keccak_f1600_x1_avx512_mc :=
  keccak_vector_quiet_of Solution.X86.SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE
    (by decide +kernel)

end FrodoAsm.Witness.Runs.X86
