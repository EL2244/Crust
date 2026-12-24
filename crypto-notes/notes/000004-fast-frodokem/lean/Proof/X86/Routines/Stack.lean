import Proof.Bridge.Stack
import Proof.Bridge.X86.Routines

/-! # The stack pointer during a call of each x86-64 routine -/

namespace FrodoAsm.X86

open Bridge Bridge.X86

theorem FRODO_SAMPLE_SUBROUTINE_STACK : stack_held frodo_sample_mc 0 :=
  stack_held_of_passes fetches passes_frodo_sample (by decide +kernel)

theorem FRODO_AES_AS_AESNI_SUBROUTINE_STACK : stack_held frodo_aes_as_aesni_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_as_aesni (by decide +kernel)

theorem FRODO_AES_AS_VAES_SUBROUTINE_STACK : stack_held frodo_aes_as_vaes_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_as_vaes (by decide +kernel)

theorem FRODO_AES_AS_VL_SUBROUTINE_STACK : stack_held frodo_aes_as_vl_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_as_vl (by decide +kernel)

theorem FRODO_AES_AS_VNNI_SUBROUTINE_STACK : stack_held frodo_aes_as_vnni_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_as_vnni (by decide +kernel)

theorem FRODO_AES_AS_WINO_SUBROUTINE_STACK : stack_held frodo_aes_as_wino_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_as_wino (by decide +kernel)

theorem FRODO_AES_SA_AESNI_SUBROUTINE_STACK : stack_held frodo_aes_sa_aesni_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_sa_aesni (by decide +kernel)

theorem FRODO_AES_SA_VAES_SUBROUTINE_STACK : stack_held frodo_aes_sa_vaes_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_sa_vaes (by decide +kernel)

theorem FRODO_AES_SA_VL_SUBROUTINE_STACK : stack_held frodo_aes_sa_vl_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_sa_vl (by decide +kernel)

theorem FRODO_AES_SA_VNNI_SUBROUTINE_STACK : stack_held frodo_aes_sa_vnni_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_sa_vnni (by decide +kernel)

theorem FRODO_AES_SA_WINO_SUBROUTINE_STACK : stack_held frodo_aes_sa_wino_mc 144 :=
  stack_held_of_passes fetches passes_frodo_aes_sa_wino (by decide +kernel)

theorem FRODO_ROWS_AS_AVX2_SUBROUTINE_STACK : stack_held frodo_rows_as_avx2_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_as_avx2 (by decide +kernel)

theorem FRODO_ROWS_AS_VL_SUBROUTINE_STACK : stack_held frodo_rows_as_vl_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_as_vl (by decide +kernel)

theorem FRODO_ROWS_AS_VNNI_SUBROUTINE_STACK : stack_held frodo_rows_as_vnni_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_as_vnni (by decide +kernel)

theorem FRODO_ROWS_SA_AVX2_SUBROUTINE_STACK : stack_held frodo_rows_sa_avx2_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_sa_avx2 (by decide +kernel)

theorem FRODO_ROWS_SA_VL_SUBROUTINE_STACK : stack_held frodo_rows_sa_vl_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_sa_vl (by decide +kernel)

theorem FRODO_ROWS_SA_VNNI_SUBROUTINE_STACK : stack_held frodo_rows_sa_vnni_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_sa_vnni (by decide +kernel)

theorem FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_STACK : stack_held frodo_shake_rows4_avx2_mc 1696 :=
  stack_held_of_passes fetches passes_frodo_shake_rows4_avx2 (by decide +kernel)

theorem FRODO_SHAKE_ROWS4_VL_SUBROUTINE_STACK : stack_held frodo_shake_rows4_vl_mc 0 :=
  stack_held_of_passes fetches passes_frodo_shake_rows4_vl (by decide +kernel)

theorem FRODO_SHAKE_ROWS8_SUBROUTINE_STACK : stack_held frodo_shake_rows8_mc 0 :=
  stack_held_of_passes fetches passes_frodo_shake_rows8 (by decide +kernel)

theorem FRODO_SPONGE2_SUBROUTINE_STACK : stack_held frodo_sponge2_mc 0 :=
  stack_held_of_passes fetches passes_frodo_sponge2 (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_STACK : stack_held sha3_keccak_f1600_x1_avx512_mc 0 :=
  stack_held_of_passes fetches passes_sha3_keccak_f1600_x1_avx512 (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK : stack_held sha3_keccak_f1600_x1_scalar_mc 256 :=
  stack_held_of_passes fetches passes_sha3_keccak_f1600_x1_scalar (by decide +kernel)

theorem SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_STACK : stack_held sha3_keccak_f1600_x2_avx2_mc 832 :=
  stack_held_of_passes fetches passes_sha3_keccak_f1600_x2_avx2 (by decide +kernel)

end FrodoAsm.X86
