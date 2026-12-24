import Spec.ArmStatements
import Spec.Contracts
import Spec.Stack
import Spec.X86Statements
import Gen.Arm.FrodoAsDot
import Gen.Arm.FrodoAsMla
import Gen.Arm.FrodoPrepDot
import Gen.Arm.FrodoPrepMla
import Gen.Arm.FrodoRowsAsDot
import Gen.Arm.FrodoRowsAsMla
import Gen.Arm.FrodoRowsSaDot
import Gen.Arm.FrodoRowsSaMla
import Gen.Arm.FrodoSaDot
import Gen.Arm.FrodoSaMla
import Gen.Arm.FrodoSample
import Gen.Arm.FrodoSqueeze2
import Gen.Arm.FrodoSqueeze3
import Gen.Arm.FrodoSqueeze4
import Gen.Arm.Sha3KeccakF1600X1Scalar
import Gen.Arm.Sha3KeccakF1600X1Sha3
import Gen.X86.FrodoAesAsAesni
import Gen.X86.FrodoAesAsVaes
import Gen.X86.FrodoAesAsVl
import Gen.X86.FrodoAesAsVnni
import Gen.X86.FrodoAesAsWino
import Gen.X86.FrodoAesSaAesni
import Gen.X86.FrodoAesSaVaes
import Gen.X86.FrodoAesSaVl
import Gen.X86.FrodoAesSaVnni
import Gen.X86.FrodoAesSaWino
import Gen.X86.FrodoRowsAsAvx2
import Gen.X86.FrodoRowsAsVl
import Gen.X86.FrodoRowsAsVnni
import Gen.X86.FrodoRowsSaAvx2
import Gen.X86.FrodoRowsSaVl
import Gen.X86.FrodoRowsSaVnni
import Gen.X86.FrodoSample
import Gen.X86.FrodoShakeRows4Avx2
import Gen.X86.FrodoShakeRows4Vl
import Gen.X86.FrodoShakeRows8
import Gen.X86.FrodoSponge2
import Gen.X86.Sha3KeccakF1600X1Avx512
import Gen.X86.Sha3KeccakF1600X1Scalar
import Gen.X86.Sha3KeccakF1600X2Avx2

/-!
# The claims

Each claim is a proposition here and a theorem of the same name in `Solution.lean`. This file imports
`Spec/`, `Gen/` and the shared notes on processors and standards alone.

A claim on a routine is about machine code: the bytes `<routine>_mc` of `Gen/`, loaded at any address
and run by the processor model of note 000015. `call` of `Spec/Call.lean` says what a call is. On
aarch64 `entry` puts before them the landing pad at which the crate enters.

* `_CORRECT`: a call returns and leaves the value that `Spec/Frodo.lean` or `Spec/Keccak.lean` gives.
* `_SAFE`: the events of a call (the address of each instruction, the address, size and direction of
  each access, and whether each branch is taken) are a function of its arguments, of the address of
  the code, of the stack pointer and of the return address, whatever the memory holds. Each access is
  inside a listed region.
* `_CONTRACT`: a call meets the contract that Verus assumes of it, as `Gen/Verus.lean` prints it. Under
  the same hypotheses it is safe as in `_SAFE`, in the references of the contract, the tables and the frame.
* `_STACK`: while a call uses its frame, the stack pointer is at the low end of the frame
  (`Spec/Stack.lean`).

The number of a first row and a count of blocks are public, as all arguments are. Every aarch64 claim
assumes code at a multiple of 4, and the first three a stack pointer that is a multiple of 16, also
where the routine has no frame.

In the first three, each step of a call is in the code, and a call changes only the listed memory,
the registers and flags that the calling convention lets a callee change and, on x86-64, the stack pointer, by the return.
-/

namespace FrodoAsm.Challenge

namespace X86

open FrodoAsm.X86 Spec.X86

def FRODO_SAMPLE_SUBROUTINE_CORRECT : Prop :=
  sample_correct frodo_sample_mc

def FRODO_SAMPLE_SUBROUTINE_SAFE : Prop :=
  sample_safe frodo_sample_mc

def FRODO_AES_AS_AESNI_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_as_aesni_mc aes_as_product fun _ => True

def FRODO_AES_AS_AESNI_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_as_aesni_mc

def FRODO_AES_AS_VAES_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_as_vaes_mc aes_as_product fun _ => True

def FRODO_AES_AS_VAES_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_as_vaes_mc

def FRODO_AES_AS_VL_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_as_vl_mc aes_as_product high_zero

def FRODO_AES_AS_VL_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_as_vl_mc

def FRODO_AES_AS_VNNI_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_as_vnni_mc aes_as_product high_zero

def FRODO_AES_AS_VNNI_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_as_vnni_mc

def FRODO_AES_AS_WINO_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_as_wino_mc aes_as_product high_zero

def FRODO_AES_AS_WINO_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_as_wino_mc

def FRODO_AES_SA_AESNI_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_sa_aesni_mc aes_sa_product fun _ => True

def FRODO_AES_SA_AESNI_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_sa_aesni_mc

def FRODO_AES_SA_VAES_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_sa_vaes_mc aes_sa_product fun _ => True

def FRODO_AES_SA_VAES_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_sa_vaes_mc

def FRODO_AES_SA_VL_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_sa_vl_mc aes_sa_product high_zero

def FRODO_AES_SA_VL_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_sa_vl_mc

def FRODO_AES_SA_VNNI_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_sa_vnni_mc aes_sa_product high_zero

def FRODO_AES_SA_VNNI_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_sa_vnni_mc

def FRODO_AES_SA_WINO_SUBROUTINE_CORRECT : Prop :=
  aes_correct frodo_aes_sa_wino_mc aes_sa_product high_zero

def FRODO_AES_SA_WINO_SUBROUTINE_SAFE : Prop :=
  aes_safe frodo_aes_sa_wino_mc

def FRODO_ROWS_AS_AVX2_SUBROUTINE_CORRECT : Prop :=
  rows_as_correct frodo_rows_as_avx2_mc fun _ => True

def FRODO_ROWS_AS_AVX2_SUBROUTINE_SAFE : Prop :=
  rows_as_safe frodo_rows_as_avx2_mc

def FRODO_ROWS_AS_VL_SUBROUTINE_CORRECT : Prop :=
  rows_as_correct frodo_rows_as_vl_mc high_zero

def FRODO_ROWS_AS_VL_SUBROUTINE_SAFE : Prop :=
  rows_as_safe frodo_rows_as_vl_mc

def FRODO_ROWS_AS_VNNI_SUBROUTINE_CORRECT : Prop :=
  rows_as_correct frodo_rows_as_vnni_mc high_zero

def FRODO_ROWS_AS_VNNI_SUBROUTINE_SAFE : Prop :=
  rows_as_safe frodo_rows_as_vnni_mc

def FRODO_ROWS_SA_AVX2_SUBROUTINE_CORRECT : Prop :=
  rows_sa_correct frodo_rows_sa_avx2_mc 4 fun _ => True

def FRODO_ROWS_SA_AVX2_SUBROUTINE_SAFE : Prop :=
  rows_sa_safe frodo_rows_sa_avx2_mc 4

def FRODO_ROWS_SA_VL_SUBROUTINE_CORRECT : Prop :=
  rows_sa_correct frodo_rows_sa_vl_mc 8 high_zero

def FRODO_ROWS_SA_VL_SUBROUTINE_SAFE : Prop :=
  rows_sa_safe frodo_rows_sa_vl_mc 8

def FRODO_ROWS_SA_VNNI_SUBROUTINE_CORRECT : Prop :=
  rows_sa_correct frodo_rows_sa_vnni_mc 8 high_zero

def FRODO_ROWS_SA_VNNI_SUBROUTINE_SAFE : Prop :=
  rows_sa_safe frodo_rows_sa_vnni_mc 8

def FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CORRECT : Prop :=
  shake_rows_correct frodo_shake_rows4_avx2_mc 4 1696 (fun _ => True)

def FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_SAFE : Prop :=
  shake_rows_safe frodo_shake_rows4_avx2_mc 4 1696

def FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CORRECT : Prop :=
  shake_rows_correct frodo_shake_rows4_vl_mc 4 0 high_zero

def FRODO_SHAKE_ROWS4_VL_SUBROUTINE_SAFE : Prop :=
  shake_rows_safe frodo_shake_rows4_vl_mc 4 0

def FRODO_SHAKE_ROWS8_SUBROUTINE_CORRECT : Prop :=
  shake_rows_correct frodo_shake_rows8_mc 8 0 high_zero

def FRODO_SHAKE_ROWS8_SUBROUTINE_SAFE : Prop :=
  shake_rows_safe frodo_shake_rows8_mc 8 0

def FRODO_SPONGE2_SUBROUTINE_CORRECT : Prop :=
  sponge2_correct frodo_sponge2_mc

def FRODO_SPONGE2_SUBROUTINE_SAFE : Prop :=
  sponge2_safe frodo_sponge2_mc

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT : Prop :=
  keccak_correct sha3_keccak_f1600_x1_scalar_mc

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE : Prop :=
  keccak_safe sha3_keccak_f1600_x1_scalar_mc

def SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CORRECT : Prop :=
  keccak_pair_correct sha3_keccak_f1600_x2_avx2_mc

def SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_SAFE : Prop :=
  keccak_pair_safe sha3_keccak_f1600_x2_avx2_mc

def SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT : Prop :=
  keccak_vector_correct sha3_keccak_f1600_x1_avx512_mc

def SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE : Prop :=
  keccak_vector_safe sha3_keccak_f1600_x1_avx512_mc

end X86

namespace Arm

open FrodoAsm.Arm Spec.Arm

def FRODO_SAMPLE_SUBROUTINE_CORRECT : Prop :=
  sample_correct (entry frodo_sample_mc)

def FRODO_SAMPLE_SUBROUTINE_SAFE : Prop :=
  sample_safe (entry frodo_sample_mc)

def FRODO_AS_DOT_SUBROUTINE_CORRECT : Prop :=
  as_tile_correct (entry frodo_as_dot_mc) .Dot 4

def FRODO_AS_DOT_SUBROUTINE_SAFE : Prop :=
  as_tile_safe (entry frodo_as_dot_mc) 4

def FRODO_AS_MLA_SUBROUTINE_CORRECT : Prop :=
  as_tile_correct (entry frodo_as_mla_mc) .Mla 8

def FRODO_AS_MLA_SUBROUTINE_SAFE : Prop :=
  as_tile_safe (entry frodo_as_mla_mc) 8

def FRODO_PREP_DOT_SUBROUTINE_CORRECT : Prop :=
  prep_correct (entry frodo_prep_dot_mc) .Dot

def FRODO_PREP_DOT_SUBROUTINE_SAFE : Prop :=
  prep_safe (entry frodo_prep_dot_mc)

def FRODO_PREP_MLA_SUBROUTINE_CORRECT : Prop :=
  prep_correct (entry frodo_prep_mla_mc) .Mla

def FRODO_PREP_MLA_SUBROUTINE_SAFE : Prop :=
  prep_safe (entry frodo_prep_mla_mc)

def FRODO_ROWS_AS_DOT_SUBROUTINE_CORRECT : Prop :=
  rows_as_correct (entry frodo_rows_as_dot_mc) .Dot 64

def FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE : Prop :=
  rows_as_safe (entry frodo_rows_as_dot_mc) 64

def FRODO_ROWS_AS_MLA_SUBROUTINE_CORRECT : Prop :=
  rows_as_correct (entry frodo_rows_as_mla_mc) .Mla 0

def FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE : Prop :=
  rows_as_safe (entry frodo_rows_as_mla_mc) 0

def FRODO_ROWS_SA_DOT_SUBROUTINE_CORRECT : Prop :=
  rows_sa_correct (entry frodo_rows_sa_dot_mc) .Dot

def FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE : Prop :=
  rows_sa_safe (entry frodo_rows_sa_dot_mc)

def FRODO_ROWS_SA_MLA_SUBROUTINE_CORRECT : Prop :=
  rows_sa_correct (entry frodo_rows_sa_mla_mc) .Mla

def FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE : Prop :=
  rows_sa_safe (entry frodo_rows_sa_mla_mc)

def FRODO_SA_DOT_SUBROUTINE_CORRECT : Prop :=
  sa_tile_correct (entry frodo_sa_dot_mc) .Dot

def FRODO_SA_DOT_SUBROUTINE_SAFE : Prop :=
  sa_tile_safe (entry frodo_sa_dot_mc) .Dot

def FRODO_SA_MLA_SUBROUTINE_CORRECT : Prop :=
  sa_tile_correct (entry frodo_sa_mla_mc) .Mla

def FRODO_SA_MLA_SUBROUTINE_SAFE : Prop :=
  sa_tile_safe (entry frodo_sa_mla_mc) .Mla

def FRODO_SQUEEZE2_SUBROUTINE_CORRECT : Prop :=
  squeeze_correct (entry frodo_squeeze2_mc) 2 224

def FRODO_SQUEEZE2_SUBROUTINE_SAFE : Prop :=
  squeeze_safe (entry frodo_squeeze2_mc) 2 224

def FRODO_SQUEEZE3_SUBROUTINE_CORRECT : Prop :=
  squeeze_correct (entry frodo_squeeze3_mc) 3 224

def FRODO_SQUEEZE3_SUBROUTINE_SAFE : Prop :=
  squeeze_safe (entry frodo_squeeze3_mc) 3 224

def FRODO_SQUEEZE4_SUBROUTINE_CORRECT : Prop :=
  squeeze_correct (entry frodo_squeeze4_mc) 4 624

def FRODO_SQUEEZE4_SUBROUTINE_SAFE : Prop :=
  squeeze_safe (entry frodo_squeeze4_mc) 4 624

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CORRECT : Prop :=
  keccak_correct (entry sha3_keccak_f1600_x1_scalar_mc) 128

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE : Prop :=
  keccak_safe (entry sha3_keccak_f1600_x1_scalar_mc) 128

def SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CORRECT : Prop :=
  keccak_correct (entry sha3_keccak_f1600_x1_sha3_mc) 64

def SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE : Prop :=
  keccak_safe (entry sha3_keccak_f1600_x1_sha3_mc) 64

end Arm

/-! ## The Verus contracts -/

namespace X86

open FrodoAsm.X86

def FRODO_SAMPLE_SUBROUTINE_CONTRACT : Prop :=
  sample_contract frodo_sample_mc

def FRODO_AES_AS_AESNI_SUBROUTINE_CONTRACT : Prop :=
  aes_as_contract frodo_aes_as_aesni_mc .Aesni

def FRODO_AES_AS_VAES_SUBROUTINE_CONTRACT : Prop :=
  aes_as_contract frodo_aes_as_vaes_mc .Vaes

def FRODO_AES_AS_VL_SUBROUTINE_CONTRACT : Prop :=
  aes_as_contract frodo_aes_as_vl_mc .VnniYmm

def FRODO_AES_AS_VNNI_SUBROUTINE_CONTRACT : Prop :=
  aes_as_contract frodo_aes_as_vnni_mc .Vnni

def FRODO_AES_AS_WINO_SUBROUTINE_CONTRACT : Prop :=
  aes_as_contract frodo_aes_as_wino_mc .Wino

def FRODO_AES_SA_AESNI_SUBROUTINE_CONTRACT : Prop :=
  aes_sa_contract frodo_aes_sa_aesni_mc .Aesni

def FRODO_AES_SA_VAES_SUBROUTINE_CONTRACT : Prop :=
  aes_sa_contract frodo_aes_sa_vaes_mc .Vaes

def FRODO_AES_SA_VL_SUBROUTINE_CONTRACT : Prop :=
  aes_sa_contract frodo_aes_sa_vl_mc .VnniYmm

def FRODO_AES_SA_VNNI_SUBROUTINE_CONTRACT : Prop :=
  aes_sa_contract frodo_aes_sa_vnni_mc .Vnni

def FRODO_AES_SA_WINO_SUBROUTINE_CONTRACT : Prop :=
  aes_sa_contract frodo_aes_sa_wino_mc .Wino

def FRODO_ROWS_AS_AVX2_SUBROUTINE_CONTRACT : Prop :=
  rows_as_contract frodo_rows_as_avx2_mc .Avx2

def FRODO_ROWS_AS_VL_SUBROUTINE_CONTRACT : Prop :=
  rows_as_contract frodo_rows_as_vl_mc .VnniYmm

def FRODO_ROWS_AS_VNNI_SUBROUTINE_CONTRACT : Prop :=
  rows_as_contract frodo_rows_as_vnni_mc .Vnni

def FRODO_ROWS_SA_AVX2_SUBROUTINE_CONTRACT : Prop :=
  rows_sa_contract frodo_rows_sa_avx2_mc .Avx2

def FRODO_ROWS_SA_VL_SUBROUTINE_CONTRACT : Prop :=
  rows_sa_contract frodo_rows_sa_vl_mc .VnniYmm

def FRODO_ROWS_SA_VNNI_SUBROUTINE_CONTRACT : Prop :=
  rows_sa_contract frodo_rows_sa_vnni_mc .Vnni

def FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_CONTRACT : Prop :=
  shake_rows_contract frodo_shake_rows4_avx2_mc .Avx2 1696

def FRODO_SHAKE_ROWS4_VL_SUBROUTINE_CONTRACT : Prop :=
  shake_rows_contract frodo_shake_rows4_vl_mc .Vl 0

def FRODO_SHAKE_ROWS8_SUBROUTINE_CONTRACT : Prop :=
  shake_rows_contract frodo_shake_rows8_mc .Zmm 0

def FRODO_SPONGE2_SUBROUTINE_CONTRACT : Prop :=
  sponge2_contract frodo_sponge2_mc

def SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CONTRACT : Prop :=
  permute_contract sha3_keccak_f1600_x1_avx512_mc 0

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT : Prop :=
  permute_contract sha3_keccak_f1600_x1_scalar_mc 256

def SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_CONTRACT : Prop :=
  permute_pair_contract sha3_keccak_f1600_x2_avx2_mc

end X86

namespace Arm

open FrodoAsm.Arm

def FRODO_SAMPLE_SUBROUTINE_CONTRACT : Prop :=
  sample_contract (entry frodo_sample_mc)

def FRODO_PREP_DOT_SUBROUTINE_CONTRACT : Prop :=
  prepare_contract (entry frodo_prep_dot_mc) .Dot

def FRODO_PREP_MLA_SUBROUTINE_CONTRACT : Prop :=
  prepare_contract (entry frodo_prep_mla_mc) .Mla

def FRODO_SA_DOT_SUBROUTINE_CONTRACT : Prop :=
  sa_tile_contract (entry frodo_sa_dot_mc) .Dot

def FRODO_SA_MLA_SUBROUTINE_CONTRACT : Prop :=
  sa_tile_contract (entry frodo_sa_mla_mc) .Mla

def FRODO_AS_DOT_SUBROUTINE_CONTRACT : Prop :=
  as_tile_contract (entry frodo_as_dot_mc) .Dot

def FRODO_AS_MLA_SUBROUTINE_CONTRACT : Prop :=
  as_tile_contract (entry frodo_as_mla_mc) .Mla

def FRODO_ROWS_AS_DOT_SUBROUTINE_CONTRACT : Prop :=
  table_rows_as_contract (entry frodo_rows_as_dot_mc) .Dot 64

def FRODO_ROWS_AS_MLA_SUBROUTINE_CONTRACT : Prop :=
  table_rows_as_contract (entry frodo_rows_as_mla_mc) .Mla 0

def FRODO_ROWS_SA_DOT_SUBROUTINE_CONTRACT : Prop :=
  table_rows_sa_contract (entry frodo_rows_sa_dot_mc) .Dot

def FRODO_ROWS_SA_MLA_SUBROUTINE_CONTRACT : Prop :=
  table_rows_sa_contract (entry frodo_rows_sa_mla_mc) .Mla

def FRODO_SQUEEZE2_SUBROUTINE_CONTRACT : Prop :=
  squeeze_rows_contract (entry frodo_squeeze2_mc) .Two 224

def FRODO_SQUEEZE3_SUBROUTINE_CONTRACT : Prop :=
  squeeze_rows_contract (entry frodo_squeeze3_mc) .Three 224

def FRODO_SQUEEZE4_SUBROUTINE_CONTRACT : Prop :=
  squeeze_rows_contract (entry frodo_squeeze4_mc) .Four 624

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_CONTRACT : Prop :=
  permute_contract (entry sha3_keccak_f1600_x1_scalar_mc) 128

def SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_CONTRACT : Prop :=
  permute_contract (entry sha3_keccak_f1600_x1_sha3_mc) 64

end Arm

namespace Verus

/-- AES of note 000014 is `cipher` of `aes/spec.rs`, at ten rounds. -/
def CIPHER : Prop :=
  ∀ [Verus.Unspecified] (inp rk : List (BitVec 8)), inp.length = 16 → rk.length = 176 →
    Verus.cipher inp 10 rk = Frodo.cipher inp rk

/-- Keccak-f[1600] of note 000014 is `keccak_p` of `sha3/spec.rs`. -/
def KECCAK_P : Prop :=
  ∀ [Verus.Unspecified] (s : List (BitVec 64)), s.length = 25 → Verus.keccak_p s = Keccak.keccak_f s

end Verus

/-! ## The stack pointer -/

namespace X86

open FrodoAsm.X86

def FRODO_SAMPLE_SUBROUTINE_STACK : Prop :=
  stack_held frodo_sample_mc 0

def FRODO_AES_AS_AESNI_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_as_aesni_mc 144

def FRODO_AES_AS_VAES_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_as_vaes_mc 144

def FRODO_AES_AS_VL_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_as_vl_mc 144

def FRODO_AES_AS_VNNI_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_as_vnni_mc 144

def FRODO_AES_AS_WINO_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_as_wino_mc 144

def FRODO_AES_SA_AESNI_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_sa_aesni_mc 144

def FRODO_AES_SA_VAES_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_sa_vaes_mc 144

def FRODO_AES_SA_VL_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_sa_vl_mc 144

def FRODO_AES_SA_VNNI_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_sa_vnni_mc 144

def FRODO_AES_SA_WINO_SUBROUTINE_STACK : Prop :=
  stack_held frodo_aes_sa_wino_mc 144

def FRODO_ROWS_AS_AVX2_SUBROUTINE_STACK : Prop :=
  stack_held frodo_rows_as_avx2_mc 0

def FRODO_ROWS_AS_VL_SUBROUTINE_STACK : Prop :=
  stack_held frodo_rows_as_vl_mc 0

def FRODO_ROWS_AS_VNNI_SUBROUTINE_STACK : Prop :=
  stack_held frodo_rows_as_vnni_mc 0

def FRODO_ROWS_SA_AVX2_SUBROUTINE_STACK : Prop :=
  stack_held frodo_rows_sa_avx2_mc 0

def FRODO_ROWS_SA_VL_SUBROUTINE_STACK : Prop :=
  stack_held frodo_rows_sa_vl_mc 0

def FRODO_ROWS_SA_VNNI_SUBROUTINE_STACK : Prop :=
  stack_held frodo_rows_sa_vnni_mc 0

def FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_STACK : Prop :=
  stack_held frodo_shake_rows4_avx2_mc 1696

def FRODO_SHAKE_ROWS4_VL_SUBROUTINE_STACK : Prop :=
  stack_held frodo_shake_rows4_vl_mc 0

def FRODO_SHAKE_ROWS8_SUBROUTINE_STACK : Prop :=
  stack_held frodo_shake_rows8_mc 0

def FRODO_SPONGE2_SUBROUTINE_STACK : Prop :=
  stack_held frodo_sponge2_mc 0

def SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_STACK : Prop :=
  stack_held sha3_keccak_f1600_x1_avx512_mc 0

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK : Prop :=
  stack_held sha3_keccak_f1600_x1_scalar_mc 256

def SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_STACK : Prop :=
  stack_held sha3_keccak_f1600_x2_avx2_mc 832

end X86

namespace Arm

open FrodoAsm.Arm

def FRODO_SAMPLE_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_sample_mc) 0

def FRODO_PREP_DOT_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_prep_dot_mc) 0

def FRODO_PREP_MLA_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_prep_mla_mc) 0

def FRODO_SA_DOT_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_sa_dot_mc) 464

def FRODO_SA_MLA_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_sa_mla_mc) 464

def FRODO_AS_DOT_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_as_dot_mc) 464

def FRODO_AS_MLA_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_as_mla_mc) 464

def FRODO_ROWS_AS_DOT_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_rows_as_dot_mc) 64

def FRODO_ROWS_AS_MLA_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_rows_as_mla_mc) 0

def FRODO_ROWS_SA_DOT_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_rows_sa_dot_mc) 0

def FRODO_ROWS_SA_MLA_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_rows_sa_mla_mc) 0

def FRODO_SQUEEZE2_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_squeeze2_mc) 224

def FRODO_SQUEEZE3_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_squeeze3_mc) 224

def FRODO_SQUEEZE4_SUBROUTINE_STACK : Prop :=
  stack_held (entry frodo_squeeze4_mc) 624

def SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK : Prop :=
  stack_held (entry sha3_keccak_f1600_x1_scalar_mc) 128

def SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_STACK : Prop :=
  stack_held (entry sha3_keccak_f1600_x1_sha3_mc) 64

end Arm

end FrodoAsm.Challenge
