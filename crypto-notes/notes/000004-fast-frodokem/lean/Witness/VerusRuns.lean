import Solution
import Witness.VerusCalls

/-!
# A run for each theorem on the contracts

Each theorem here has the name of a theorem of `Solution.lean`, and follows from it at arguments that
meet all its hypotheses. `tools/Runs.lean` checks that every claim is here.
-/

namespace FrodoAsm.Witness.Runs

open Witness.Verus

theorem X86.FRODO_SAMPLE_SUBROUTINE_CONTRACT :
    X86.sample_called X86.frodo_sample_mc :=
  X86.sample_called_of Solution.X86.FRODO_SAMPLE_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_AS_AESNI_SUBROUTINE_CONTRACT :
    X86.aes_as_called X86.frodo_aes_as_aesni_mc .Aesni :=
  X86.aes_as_called_of Solution.X86.FRODO_AES_AS_AESNI_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_AS_VAES_SUBROUTINE_CONTRACT :
    X86.aes_as_called X86.frodo_aes_as_vaes_mc .Vaes :=
  X86.aes_as_called_of Solution.X86.FRODO_AES_AS_VAES_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_AS_VL_SUBROUTINE_CONTRACT :
    X86.aes_as_called X86.frodo_aes_as_vl_mc .VnniYmm :=
  X86.aes_as_called_of Solution.X86.FRODO_AES_AS_VL_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_AS_VNNI_SUBROUTINE_CONTRACT :
    X86.aes_as_called X86.frodo_aes_as_vnni_mc .Vnni :=
  X86.aes_as_called_of Solution.X86.FRODO_AES_AS_VNNI_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_AS_WINO_SUBROUTINE_CONTRACT :
    X86.aes_as_called X86.frodo_aes_as_wino_mc .Wino :=
  X86.aes_as_called_of Solution.X86.FRODO_AES_AS_WINO_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_SA_AESNI_SUBROUTINE_CONTRACT :
    X86.aes_sa_called X86.frodo_aes_sa_aesni_mc .Aesni :=
  X86.aes_sa_called_of Solution.X86.FRODO_AES_SA_AESNI_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_SA_VAES_SUBROUTINE_CONTRACT :
    X86.aes_sa_called X86.frodo_aes_sa_vaes_mc .Vaes :=
  X86.aes_sa_called_of Solution.X86.FRODO_AES_SA_VAES_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_SA_VL_SUBROUTINE_CONTRACT :
    X86.aes_sa_called X86.frodo_aes_sa_vl_mc .VnniYmm :=
  X86.aes_sa_called_of Solution.X86.FRODO_AES_SA_VL_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_SA_VNNI_SUBROUTINE_CONTRACT :
    X86.aes_sa_called X86.frodo_aes_sa_vnni_mc .Vnni :=
  X86.aes_sa_called_of Solution.X86.FRODO_AES_SA_VNNI_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_AES_SA_WINO_SUBROUTINE_CONTRACT :
    X86.aes_sa_called X86.frodo_aes_sa_wino_mc .Wino :=
  X86.aes_sa_called_of Solution.X86.FRODO_AES_SA_WINO_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_ROWS_AS_AVX2_SUBROUTINE_CONTRACT :
    X86.rows_as_called X86.frodo_rows_as_avx2_mc .Avx2 :=
  X86.rows_as_called_of Solution.X86.FRODO_ROWS_AS_AVX2_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_ROWS_AS_VL_SUBROUTINE_CONTRACT :
    X86.rows_as_called X86.frodo_rows_as_vl_mc .VnniYmm :=
  X86.rows_as_called_of Solution.X86.FRODO_ROWS_AS_VL_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_ROWS_AS_VNNI_SUBROUTINE_CONTRACT :
    X86.rows_as_called X86.frodo_rows_as_vnni_mc .Vnni :=
  X86.rows_as_called_of Solution.X86.FRODO_ROWS_AS_VNNI_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_ROWS_SA_AVX2_SUBROUTINE_CONTRACT :
    X86.rows_sa_called X86.frodo_rows_sa_avx2_mc .Avx2 :=
  X86.rows_sa_called_of Solution.X86.FRODO_ROWS_SA_AVX2_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_ROWS_SA_VL_SUBROUTINE_CONTRACT :
    X86.rows_sa_called X86.frodo_rows_sa_vl_mc .VnniYmm :=
  X86.rows_sa_called_of Solution.X86.FRODO_ROWS_SA_VL_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_ROWS_SA_VNNI_SUBROUTINE_CONTRACT :
    X86.rows_sa_called X86.frodo_rows_sa_vnni_mc .Vnni :=
  X86.rows_sa_called_of Solution.X86.FRODO_ROWS_SA_VNNI_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CONTRACT :
    X86.shake_rows_called X86.frodo_shake_rows4_avx2_mc .Avx2 1696 :=
  X86.shake_rows_called_of Solution.X86.FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem X86.FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CONTRACT :
    X86.shake_rows_called X86.frodo_shake_rows4_vl_mc .Vl 0 :=
  X86.shake_rows_called_of Solution.X86.FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem X86.FRODO_SHAKE_ROWS8_SUBROUTINE_CONTRACT :
    X86.shake_rows_called X86.frodo_shake_rows8_mc .Zmm 0 :=
  X86.shake_rows_called_of Solution.X86.FRODO_SHAKE_ROWS8_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem X86.FRODO_SPONGE2_SUBROUTINE_CONTRACT :
    X86.sponge2_called X86.frodo_sponge2_mc :=
  X86.sponge2_called_of Solution.X86.FRODO_SPONGE2_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem X86.SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CONTRACT :
    X86.permute_called X86.sha3_keccak_f1600_x1_avx512_mc 0 :=
  X86.permute_called_of Solution.X86.SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem X86.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT :
    X86.permute_called X86.sha3_keccak_f1600_x1_scalar_mc 256 :=
  X86.permute_called_of Solution.X86.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem X86.SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CONTRACT :
    X86.permute_pair_called X86.sha3_keccak_f1600_x2_avx2_mc :=
  X86.permute_pair_called_of Solution.X86.SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_SAMPLE_SUBROUTINE_CONTRACT :
    Arm.sample_called (Arm.entry Arm.frodo_sample_mc) :=
  Arm.sample_called_of Solution.Arm.FRODO_SAMPLE_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_PREP_DOT_SUBROUTINE_CONTRACT :
    Arm.prepare_called (Arm.entry Arm.frodo_prep_dot_mc) .Dot :=
  Arm.prepare_called_of Solution.Arm.FRODO_PREP_DOT_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_PREP_MLA_SUBROUTINE_CONTRACT :
    Arm.prepare_called (Arm.entry Arm.frodo_prep_mla_mc) .Mla :=
  Arm.prepare_called_of Solution.Arm.FRODO_PREP_MLA_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_SA_DOT_SUBROUTINE_CONTRACT :
    Arm.sa_tile_called (Arm.entry Arm.frodo_sa_dot_mc) .Dot :=
  Arm.sa_tile_called_of Solution.Arm.FRODO_SA_DOT_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_SA_MLA_SUBROUTINE_CONTRACT :
    Arm.sa_tile_called (Arm.entry Arm.frodo_sa_mla_mc) .Mla :=
  Arm.sa_tile_called_of Solution.Arm.FRODO_SA_MLA_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_AS_DOT_SUBROUTINE_CONTRACT :
    Arm.as_tile_called (Arm.entry Arm.frodo_as_dot_mc) .Dot :=
  Arm.as_tile_called_of Solution.Arm.FRODO_AS_DOT_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_AS_MLA_SUBROUTINE_CONTRACT :
    Arm.as_tile_called (Arm.entry Arm.frodo_as_mla_mc) .Mla :=
  Arm.as_tile_called_of Solution.Arm.FRODO_AS_MLA_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_ROWS_AS_DOT_SUBROUTINE_CONTRACT :
    Arm.table_rows_as_called (Arm.entry Arm.frodo_rows_as_dot_mc) .Dot 64 :=
  Arm.table_rows_as_called_of Solution.Arm.FRODO_ROWS_AS_DOT_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem Arm.FRODO_ROWS_AS_MLA_SUBROUTINE_CONTRACT :
    Arm.table_rows_as_called (Arm.entry Arm.frodo_rows_as_mla_mc) .Mla 0 :=
  Arm.table_rows_as_called_of Solution.Arm.FRODO_ROWS_AS_MLA_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem Arm.FRODO_ROWS_SA_DOT_SUBROUTINE_CONTRACT :
    Arm.table_rows_sa_called (Arm.entry Arm.frodo_rows_sa_dot_mc) .Dot :=
  Arm.table_rows_sa_called_of Solution.Arm.FRODO_ROWS_SA_DOT_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_ROWS_SA_MLA_SUBROUTINE_CONTRACT :
    Arm.table_rows_sa_called (Arm.entry Arm.frodo_rows_sa_mla_mc) .Mla :=
  Arm.table_rows_sa_called_of Solution.Arm.FRODO_ROWS_SA_MLA_SUBROUTINE_CONTRACT
    (by decide +kernel)

theorem Arm.FRODO_SQUEEZE2_SUBROUTINE_CONTRACT :
    Arm.squeeze_rows_called (Arm.entry Arm.frodo_squeeze2_mc) .Two 224 :=
  Arm.squeeze_rows_called_of Solution.Arm.FRODO_SQUEEZE2_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem Arm.FRODO_SQUEEZE3_SUBROUTINE_CONTRACT :
    Arm.squeeze_rows_called (Arm.entry Arm.frodo_squeeze3_mc) .Three 224 :=
  Arm.squeeze_rows_called_of Solution.Arm.FRODO_SQUEEZE3_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem Arm.FRODO_SQUEEZE4_SUBROUTINE_CONTRACT :
    Arm.squeeze_rows_called (Arm.entry Arm.frodo_squeeze4_mc) .Four 624 :=
  Arm.squeeze_rows_called_of Solution.Arm.FRODO_SQUEEZE4_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem Arm.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT :
    Arm.permute_called (Arm.entry Arm.sha3_keccak_f1600_x1_scalar_mc) 128 :=
  Arm.permute_called_of Solution.Arm.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

theorem Arm.SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CONTRACT :
    Arm.permute_called (Arm.entry Arm.sha3_keccak_f1600_x1_sha3_mc) 64 :=
  Arm.permute_called_of Solution.Arm.SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CONTRACT
    (by decide +kernel) (by decide)

/-- Appendix B of FIPS 197, carried from the Verus function to the Lean one. -/
theorem Verus.CIPHER : Frodo.cipher (printed 16 0x3243f6a8885a308d313198a2e0370734) a1 =
    printed 16 0x3925841d02dc09fbdc118597196a0b32 :=
  (@Solution.Verus.CIPHER (least (constant 0)) _ _ (by decide +kernel) (by decide +kernel)).symm.trans
    (cipher_b _)

/-- The last lanes of the permuted zero state, carried in the same way. -/
theorem Verus.KECCAK_P : (Keccak.keccak_f Verus.zero_lanes).drop 22 =
    [0x16f53526e70465c2, 0x75f644e97f30a13b, 0xeaf1ff7b5ceca249] :=
  @Solution.Verus.KECCAK_P (constant 0) Verus.zero_lanes rfl ▸ @keccak_p_kat (constant 0)

end FrodoAsm.Witness.Runs
