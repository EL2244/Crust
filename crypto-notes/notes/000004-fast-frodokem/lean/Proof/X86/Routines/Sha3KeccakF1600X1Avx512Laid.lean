import Proof.X86.Decoded.Sha3KeccakF1600X1Avx512
import Proof.Common.EventLists
import Proof.X86.ReturningRun
import Proof.Common.LoadStore
import Proof.X86.MemFrame

/-!
# The instructions of `sha3_keccak_f1600_x1_avx512`

The code before the loop, a pass of the loop up to its jump, and the code after it, as lists. Each
list has the theorem that the code decodes to it, from
`Proof/X86/Decoded/Sha3KeccakF1600X1Avx512.lean`. Offsets are from the end of the landing pad.
-/

namespace FrodoAsm.X86

/-- Offsets 0 to 216. -/
def sha3_keccak_f1600_x1_avx512_0 : List instruction := [
  VMOVQ (VecReg 0 V128) (InMem M64 (Ea 7 none 0)),
  VMOVQ (VecReg 1 V128) (InMem M64 (Ea 7 none 8)),
  VMOVQ (VecReg 2 V128)
    (InMem M64 (Ea 7 none 16)),
  VMOVQ (VecReg 3 V128)
    (InMem M64 (Ea 7 none 24)),
  VMOVQ (VecReg 4 V128)
    (InMem M64 (Ea 7 none 32)),
  VMOVQ (VecReg 5 V128)
    (InMem M64 (Ea 7 none 40)),
  VMOVQ (VecReg 6 V128)
    (InMem M64 (Ea 7 none 48)),
  VMOVQ (VecReg 7 V128)
    (InMem M64 (Ea 7 none 56)),
  VMOVQ (VecReg 8 V128)
    (InMem M64 (Ea 7 none 64)),
  VMOVQ (VecReg 9 V128)
    (InMem M64 (Ea 7 none 72)),
  VMOVQ (VecReg 10 V128)
    (InMem M64 (Ea 7 none 80)),
  VMOVQ (VecReg 11 V128)
    (InMem M64 (Ea 7 none 88)),
  VMOVQ (VecReg 12 V128)
    (InMem M64 (Ea 7 none 96)),
  VMOVQ (VecReg 13 V128)
    (InMem M64 (Ea 7 none 104)),
  VMOVQ (VecReg 14 V128)
    (InMem M64 (Ea 7 none 112)),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 120)),
  VMOVDQA64 (VecReg 16 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 128)),
  VMOVDQA64 (VecReg 17 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 136)),
  VMOVDQA64 (VecReg 18 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 144)),
  VMOVDQA64 (VecReg 19 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 152)),
  VMOVDQA64 (VecReg 20 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 160)),
  VMOVDQA64 (VecReg 21 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 168)),
  VMOVDQA64 (VecReg 22 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 176)),
  VMOVDQA64 (VecReg 23 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 184)),
  VMOVDQA64 (VecReg 24 V128) (VecReg 15 V128),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 7 none 192)),
  VMOVDQA64 (VecReg 25 V128) (VecReg 15 V128),
  MOV (GenReg 0 G32) (Imm32 24)]

theorem sha3_keccak_f1600_x1_avx512_0_decoded :
    straight_decoded sha3_keccak_f1600_x1_avx512_tmc 0 sha3_keccak_f1600_x1_avx512_0 216 :=
  .cons sha3_keccak_f1600_x1_avx512.after_pad_4 sha3_keccak_f1600_x1_avx512.decode_4
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_8 sha3_keccak_f1600_x1_avx512.decode_8
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_13 sha3_keccak_f1600_x1_avx512.decode_13
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_18 sha3_keccak_f1600_x1_avx512.decode_18
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_23 sha3_keccak_f1600_x1_avx512.decode_23
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_28 sha3_keccak_f1600_x1_avx512.decode_28
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_33 sha3_keccak_f1600_x1_avx512.decode_33
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_38 sha3_keccak_f1600_x1_avx512.decode_38
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_43 sha3_keccak_f1600_x1_avx512.decode_43
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_48 sha3_keccak_f1600_x1_avx512.decode_48
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_53 sha3_keccak_f1600_x1_avx512.decode_53
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_58 sha3_keccak_f1600_x1_avx512.decode_58
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_63 sha3_keccak_f1600_x1_avx512.decode_63
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_68 sha3_keccak_f1600_x1_avx512.decode_68
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_73 sha3_keccak_f1600_x1_avx512.decode_73
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_78 sha3_keccak_f1600_x1_avx512.decode_78
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_83 sha3_keccak_f1600_x1_avx512.decode_83
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_89 sha3_keccak_f1600_x1_avx512.decode_89
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_97 sha3_keccak_f1600_x1_avx512.decode_97
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_103 sha3_keccak_f1600_x1_avx512.decode_103
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_111 sha3_keccak_f1600_x1_avx512.decode_111
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_117 sha3_keccak_f1600_x1_avx512.decode_117
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_125 sha3_keccak_f1600_x1_avx512.decode_125
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_131 sha3_keccak_f1600_x1_avx512.decode_131
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_139 sha3_keccak_f1600_x1_avx512.decode_139
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_145 sha3_keccak_f1600_x1_avx512.decode_145
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_153 sha3_keccak_f1600_x1_avx512.decode_153
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_159 sha3_keccak_f1600_x1_avx512.decode_159
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_167 sha3_keccak_f1600_x1_avx512.decode_167
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_173 sha3_keccak_f1600_x1_avx512.decode_173
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_181 sha3_keccak_f1600_x1_avx512.decode_181
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_187 sha3_keccak_f1600_x1_avx512.decode_187
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_195 sha3_keccak_f1600_x1_avx512.decode_195
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_201 sha3_keccak_f1600_x1_avx512.decode_201
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_209 sha3_keccak_f1600_x1_avx512.decode_209
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_215 sha3_keccak_f1600_x1_avx512.decode_215
    (.nil 216))))))))))))))))))))))))))))))))))))

/-- Offsets 216 to 1074. -/
def sha3_keccak_f1600_x1_avx512_1 : List instruction := [
  VMOVDQA64 (VecReg 26 V128) (VecReg 0 V128),
  VPTERNLOGQ (VecReg 26 V128) (VecReg 5 V128)
    (VecReg 10 V128) (Imm8 150),
  VPTERNLOGQ (VecReg 26 V128) (VecReg 16 V128)
    (VecReg 21 V128) (Imm8 150),
  VMOVDQA (VecReg 15 V128) (VecReg 1 V128),
  VPTERNLOGQ (VecReg 15 V128) (VecReg 6 V128)
    (VecReg 11 V128) (Imm8 150),
  VPTERNLOGQ (VecReg 15 V128) (VecReg 17 V128)
    (VecReg 22 V128) (Imm8 150),
  VMOVDQA64 (VecReg 27 V128) (VecReg 2 V128),
  VPTERNLOGQ (VecReg 27 V128) (VecReg 7 V128)
    (VecReg 12 V128) (Imm8 150),
  VPTERNLOGQ (VecReg 27 V128) (VecReg 18 V128)
    (VecReg 23 V128) (Imm8 150),
  VMOVDQA64 (VecReg 28 V128) (VecReg 3 V128),
  VPTERNLOGQ (VecReg 28 V128) (VecReg 8 V128)
    (VecReg 13 V128) (Imm8 150),
  VPTERNLOGQ (VecReg 28 V128) (VecReg 19 V128)
    (VecReg 24 V128) (Imm8 150),
  VMOVDQA64 (VecReg 29 V128) (VecReg 4 V128),
  VPTERNLOGQ (VecReg 29 V128) (VecReg 9 V128)
    (VecReg 14 V128) (Imm8 150),
  VPTERNLOGQ (VecReg 29 V128) (VecReg 20 V128)
    (VecReg 25 V128) (Imm8 150),
  VPROLQ (VecReg 30 V128) (VecReg 15 V128) (Imm8 1),
  VPXORQ (VecReg 30 V128) (VecReg 30 V128)
    (VecReg 29 V128),
  VPROLQ (VecReg 31 V128) (VecReg 27 V128) (Imm8 1),
  VPXORQ (VecReg 31 V128) (VecReg 31 V128)
    (VecReg 26 V128),
  VPROLQ (VecReg 26 V128) (VecReg 26 V128) (Imm8 1),
  VPXORQ (VecReg 26 V128) (VecReg 26 V128)
    (VecReg 28 V128),
  VPROLQ (VecReg 29 V128) (VecReg 29 V128) (Imm8 1),
  VPXORQ (VecReg 29 V128) (VecReg 29 V128)
    (VecReg 27 V128),
  VPROLQ (VecReg 28 V128) (VecReg 28 V128) (Imm8 1),
  VPXORQ (VecReg 28 V128) (VecReg 28 V128)
    (VecReg 15 V128),
  VPXORQ (VecReg 0 V128) (VecReg 0 V128)
    (VecReg 30 V128),
  VPXORQ (VecReg 6 V128) (VecReg 6 V128)
    (VecReg 31 V128),
  VPXORQ (VecReg 12 V128) (VecReg 12 V128)
    (VecReg 28 V128),
  VPXORQ (VecReg 19 V128) (VecReg 19 V128)
    (VecReg 29 V128),
  VPXORQ (VecReg 25 V128) (VecReg 25 V128)
    (VecReg 26 V128),
  VPROLQ (VecReg 6 V128) (VecReg 6 V128) (Imm8 44),
  VPROLQ (VecReg 12 V128) (VecReg 12 V128) (Imm8 43),
  VPROLQ (VecReg 19 V128) (VecReg 19 V128) (Imm8 21),
  VPROLQ (VecReg 25 V128) (VecReg 25 V128) (Imm8 14),
  VMOVDQA (VecReg 15 V128) (VecReg 0 V128),
  VMOVDQA64 (VecReg 27 V128) (VecReg 6 V128),
  VPTERNLOGQ (VecReg 0 V128) (VecReg 6 V128)
    (VecReg 12 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 6 V128) (VecReg 12 V128)
    (VecReg 19 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 12 V128) (VecReg 19 V128)
    (VecReg 25 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 19 V128) (VecReg 25 V128)
    (VecReg 15 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 25 V128) (VecReg 15 V128)
    (VecReg 27 V128) (Imm8 210),
  VPXORQ (VecReg 3 V128) (VecReg 3 V128)
    (VecReg 29 V128),
  VPXORQ (VecReg 9 V128) (VecReg 9 V128)
    (VecReg 26 V128),
  VPXORQ (VecReg 10 V128) (VecReg 10 V128)
    (VecReg 30 V128),
  VPXORQ (VecReg 17 V128) (VecReg 17 V128)
    (VecReg 31 V128),
  VPXORQ (VecReg 23 V128) (VecReg 23 V128)
    (VecReg 28 V128),
  VPROLQ (VecReg 3 V128) (VecReg 3 V128) (Imm8 28),
  VPROLQ (VecReg 9 V128) (VecReg 9 V128) (Imm8 20),
  VPROLQ (VecReg 10 V128) (VecReg 10 V128) (Imm8 3),
  VPROLQ (VecReg 17 V128) (VecReg 17 V128) (Imm8 45),
  VPROLQ (VecReg 23 V128) (VecReg 23 V128) (Imm8 61),
  VMOVDQA (VecReg 15 V128) (VecReg 3 V128),
  VMOVDQA64 (VecReg 27 V128) (VecReg 9 V128),
  VPTERNLOGQ (VecReg 3 V128) (VecReg 9 V128)
    (VecReg 10 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 9 V128) (VecReg 10 V128)
    (VecReg 17 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 10 V128) (VecReg 17 V128)
    (VecReg 23 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 17 V128) (VecReg 23 V128)
    (VecReg 15 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 23 V128) (VecReg 15 V128)
    (VecReg 27 V128) (Imm8 210),
  VPXORQ (VecReg 1 V128) (VecReg 1 V128)
    (VecReg 31 V128),
  VPXORQ (VecReg 7 V128) (VecReg 7 V128)
    (VecReg 28 V128),
  VPXORQ (VecReg 13 V128) (VecReg 13 V128)
    (VecReg 29 V128),
  VPXORQ (VecReg 20 V128) (VecReg 20 V128)
    (VecReg 26 V128),
  VPXORQ (VecReg 21 V128) (VecReg 21 V128)
    (VecReg 30 V128),
  VPROLQ (VecReg 1 V128) (VecReg 1 V128) (Imm8 1),
  VPROLQ (VecReg 7 V128) (VecReg 7 V128) (Imm8 6),
  VPROLQ (VecReg 13 V128) (VecReg 13 V128) (Imm8 25),
  VPROLQ (VecReg 20 V128) (VecReg 20 V128) (Imm8 8),
  VPROLQ (VecReg 21 V128) (VecReg 21 V128) (Imm8 18),
  VMOVDQA (VecReg 15 V128) (VecReg 1 V128),
  VMOVDQA64 (VecReg 27 V128) (VecReg 7 V128),
  VPTERNLOGQ (VecReg 1 V128) (VecReg 7 V128)
    (VecReg 13 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 7 V128) (VecReg 13 V128)
    (VecReg 20 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 13 V128) (VecReg 20 V128)
    (VecReg 21 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 20 V128) (VecReg 21 V128)
    (VecReg 15 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 21 V128) (VecReg 15 V128)
    (VecReg 27 V128) (Imm8 210),
  VPXORQ (VecReg 4 V128) (VecReg 4 V128)
    (VecReg 26 V128),
  VPXORQ (VecReg 5 V128) (VecReg 5 V128)
    (VecReg 30 V128),
  VPXORQ (VecReg 11 V128) (VecReg 11 V128)
    (VecReg 31 V128),
  VPXORQ (VecReg 18 V128) (VecReg 18 V128)
    (VecReg 28 V128),
  VPXORQ (VecReg 24 V128) (VecReg 24 V128)
    (VecReg 29 V128),
  VPROLQ (VecReg 4 V128) (VecReg 4 V128) (Imm8 27),
  VPROLQ (VecReg 5 V128) (VecReg 5 V128) (Imm8 36),
  VPROLQ (VecReg 11 V128) (VecReg 11 V128) (Imm8 10),
  VPROLQ (VecReg 18 V128) (VecReg 18 V128) (Imm8 15),
  VPROLQ (VecReg 24 V128) (VecReg 24 V128) (Imm8 56),
  VMOVDQA (VecReg 15 V128) (VecReg 4 V128),
  VMOVDQA64 (VecReg 27 V128) (VecReg 5 V128),
  VPTERNLOGQ (VecReg 4 V128) (VecReg 5 V128)
    (VecReg 11 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 5 V128) (VecReg 11 V128)
    (VecReg 18 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 11 V128) (VecReg 18 V128)
    (VecReg 24 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 18 V128) (VecReg 24 V128)
    (VecReg 15 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 24 V128) (VecReg 15 V128)
    (VecReg 27 V128) (Imm8 210),
  VPXORQ (VecReg 2 V128) (VecReg 2 V128)
    (VecReg 28 V128),
  VPXORQ (VecReg 8 V128) (VecReg 8 V128)
    (VecReg 29 V128),
  VPXORQ (VecReg 14 V128) (VecReg 14 V128)
    (VecReg 26 V128),
  VPXORQ (VecReg 16 V128) (VecReg 16 V128)
    (VecReg 30 V128),
  VPXORQ (VecReg 22 V128) (VecReg 22 V128)
    (VecReg 31 V128),
  VPROLQ (VecReg 2 V128) (VecReg 2 V128) (Imm8 62),
  VPROLQ (VecReg 8 V128) (VecReg 8 V128) (Imm8 55),
  VPROLQ (VecReg 14 V128) (VecReg 14 V128) (Imm8 39),
  VPROLQ (VecReg 16 V128) (VecReg 16 V128) (Imm8 41),
  VPROLQ (VecReg 22 V128) (VecReg 22 V128) (Imm8 2),
  VMOVDQA (VecReg 15 V128) (VecReg 2 V128),
  VMOVDQA64 (VecReg 27 V128) (VecReg 8 V128),
  VPTERNLOGQ (VecReg 2 V128) (VecReg 8 V128)
    (VecReg 14 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 8 V128) (VecReg 14 V128)
    (VecReg 16 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 14 V128) (VecReg 16 V128)
    (VecReg 22 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 16 V128) (VecReg 22 V128)
    (VecReg 15 V128) (Imm8 210),
  VPTERNLOGQ (VecReg 22 V128) (VecReg 15 V128)
    (VecReg 27 V128) (Imm8 210),
  VMOVQ (VecReg 15 V128)
    (InMem M64 (Ea 6 none 0)),
  VPXOR (VecReg 0 V128) (VecReg 15 V128)
    (VecReg 0 V128),
  VMOVDQA64 (VecReg 31 V128) (VecReg 1 V128),
  VMOVDQA (VecReg 1 V128) (VecReg 6 V128),
  VMOVDQA (VecReg 6 V128) (VecReg 9 V128),
  VMOVDQA64 (VecReg 9 V128) (VecReg 23 V128),
  VMOVDQA64 (VecReg 23 V128) (VecReg 14 V128),
  VMOVDQA64 (VecReg 14 V128) (VecReg 21 V128),
  VMOVDQA64 (VecReg 21 V128) (VecReg 2 V128),
  VMOVDQA (VecReg 2 V128) (VecReg 12 V128),
  VMOVDQA (VecReg 12 V128) (VecReg 13 V128),
  VMOVDQA64 (VecReg 13 V128) (VecReg 20 V128),
  VMOVDQA64 (VecReg 20 V128) (VecReg 24 V128),
  VMOVDQA64 (VecReg 24 V128) (VecReg 16 V128),
  VMOVDQA64 (VecReg 16 V128) (VecReg 4 V128),
  VMOVDQA64 (VecReg 4 V128) (VecReg 25 V128),
  VMOVDQA64 (VecReg 25 V128) (VecReg 22 V128),
  VMOVDQA64 (VecReg 22 V128) (VecReg 8 V128),
  VMOVDQA64 (VecReg 8 V128) (VecReg 17 V128),
  VMOVDQA64 (VecReg 17 V128) (VecReg 5 V128),
  VMOVDQA (VecReg 5 V128) (VecReg 3 V128),
  VMOVDQA64 (VecReg 3 V128) (VecReg 19 V128),
  VMOVDQA64 (VecReg 19 V128) (VecReg 18 V128),
  VMOVDQA64 (VecReg 18 V128) (VecReg 11 V128),
  VMOVDQA (VecReg 11 V128) (VecReg 7 V128),
  VMOVDQA (VecReg 7 V128) (VecReg 10 V128),
  VMOVDQA64 (VecReg 10 V128) (VecReg 31 V128),
  ADD (GenReg 6 G64) (Imm8 8),
  SUB (GenReg 0 G32) (Imm8 1)]

theorem sha3_keccak_f1600_x1_avx512_1_decoded :
    straight_decoded sha3_keccak_f1600_x1_avx512_tmc 216 sha3_keccak_f1600_x1_avx512_1 1074 :=
  .cons sha3_keccak_f1600_x1_avx512.after_pad_220 sha3_keccak_f1600_x1_avx512.decode_220
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_226 sha3_keccak_f1600_x1_avx512.decode_226
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_233 sha3_keccak_f1600_x1_avx512.decode_233
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_240 sha3_keccak_f1600_x1_avx512.decode_240
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_244 sha3_keccak_f1600_x1_avx512.decode_244
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_251 sha3_keccak_f1600_x1_avx512.decode_251
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_258 sha3_keccak_f1600_x1_avx512.decode_258
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_264 sha3_keccak_f1600_x1_avx512.decode_264
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_271 sha3_keccak_f1600_x1_avx512.decode_271
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_278 sha3_keccak_f1600_x1_avx512.decode_278
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_284 sha3_keccak_f1600_x1_avx512.decode_284
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_291 sha3_keccak_f1600_x1_avx512.decode_291
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_298 sha3_keccak_f1600_x1_avx512.decode_298
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_304 sha3_keccak_f1600_x1_avx512.decode_304
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_311 sha3_keccak_f1600_x1_avx512.decode_311
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_318 sha3_keccak_f1600_x1_avx512.decode_318
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_325 sha3_keccak_f1600_x1_avx512.decode_325
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_331 sha3_keccak_f1600_x1_avx512.decode_331
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_338 sha3_keccak_f1600_x1_avx512.decode_338
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_344 sha3_keccak_f1600_x1_avx512.decode_344
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_351 sha3_keccak_f1600_x1_avx512.decode_351
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_357 sha3_keccak_f1600_x1_avx512.decode_357
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_364 sha3_keccak_f1600_x1_avx512.decode_364
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_370 sha3_keccak_f1600_x1_avx512.decode_370
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_377 sha3_keccak_f1600_x1_avx512.decode_377
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_383 sha3_keccak_f1600_x1_avx512.decode_383
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_389 sha3_keccak_f1600_x1_avx512.decode_389
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_395 sha3_keccak_f1600_x1_avx512.decode_395
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_401 sha3_keccak_f1600_x1_avx512.decode_401
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_407 sha3_keccak_f1600_x1_avx512.decode_407
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_413 sha3_keccak_f1600_x1_avx512.decode_413
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_420 sha3_keccak_f1600_x1_avx512.decode_420
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_427 sha3_keccak_f1600_x1_avx512.decode_427
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_434 sha3_keccak_f1600_x1_avx512.decode_434
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_441 sha3_keccak_f1600_x1_avx512.decode_441
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_445 sha3_keccak_f1600_x1_avx512.decode_445
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_451 sha3_keccak_f1600_x1_avx512.decode_451
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_458 sha3_keccak_f1600_x1_avx512.decode_458
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_465 sha3_keccak_f1600_x1_avx512.decode_465
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_472 sha3_keccak_f1600_x1_avx512.decode_472
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_479 sha3_keccak_f1600_x1_avx512.decode_479
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_486 sha3_keccak_f1600_x1_avx512.decode_486
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_492 sha3_keccak_f1600_x1_avx512.decode_492
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_498 sha3_keccak_f1600_x1_avx512.decode_498
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_504 sha3_keccak_f1600_x1_avx512.decode_504
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_510 sha3_keccak_f1600_x1_avx512.decode_510
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_516 sha3_keccak_f1600_x1_avx512.decode_516
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_523 sha3_keccak_f1600_x1_avx512.decode_523
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_530 sha3_keccak_f1600_x1_avx512.decode_530
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_537 sha3_keccak_f1600_x1_avx512.decode_537
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_544 sha3_keccak_f1600_x1_avx512.decode_544
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_551 sha3_keccak_f1600_x1_avx512.decode_551
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_555 sha3_keccak_f1600_x1_avx512.decode_555
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_561 sha3_keccak_f1600_x1_avx512.decode_561
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_568 sha3_keccak_f1600_x1_avx512.decode_568
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_575 sha3_keccak_f1600_x1_avx512.decode_575
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_582 sha3_keccak_f1600_x1_avx512.decode_582
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_589 sha3_keccak_f1600_x1_avx512.decode_589
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_596 sha3_keccak_f1600_x1_avx512.decode_596
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_602 sha3_keccak_f1600_x1_avx512.decode_602
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_608 sha3_keccak_f1600_x1_avx512.decode_608
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_614 sha3_keccak_f1600_x1_avx512.decode_614
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_620 sha3_keccak_f1600_x1_avx512.decode_620
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_626 sha3_keccak_f1600_x1_avx512.decode_626
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_633 sha3_keccak_f1600_x1_avx512.decode_633
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_640 sha3_keccak_f1600_x1_avx512.decode_640
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_647 sha3_keccak_f1600_x1_avx512.decode_647
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_654 sha3_keccak_f1600_x1_avx512.decode_654
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_661 sha3_keccak_f1600_x1_avx512.decode_661
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_665 sha3_keccak_f1600_x1_avx512.decode_665
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_671 sha3_keccak_f1600_x1_avx512.decode_671
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_678 sha3_keccak_f1600_x1_avx512.decode_678
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_685 sha3_keccak_f1600_x1_avx512.decode_685
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_692 sha3_keccak_f1600_x1_avx512.decode_692
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_699 sha3_keccak_f1600_x1_avx512.decode_699
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_706 sha3_keccak_f1600_x1_avx512.decode_706
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_712 sha3_keccak_f1600_x1_avx512.decode_712
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_718 sha3_keccak_f1600_x1_avx512.decode_718
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_724 sha3_keccak_f1600_x1_avx512.decode_724
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_730 sha3_keccak_f1600_x1_avx512.decode_730
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_736 sha3_keccak_f1600_x1_avx512.decode_736
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_743 sha3_keccak_f1600_x1_avx512.decode_743
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_750 sha3_keccak_f1600_x1_avx512.decode_750
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_757 sha3_keccak_f1600_x1_avx512.decode_757
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_764 sha3_keccak_f1600_x1_avx512.decode_764
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_771 sha3_keccak_f1600_x1_avx512.decode_771
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_775 sha3_keccak_f1600_x1_avx512.decode_775
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_781 sha3_keccak_f1600_x1_avx512.decode_781
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_788 sha3_keccak_f1600_x1_avx512.decode_788
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_795 sha3_keccak_f1600_x1_avx512.decode_795
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_802 sha3_keccak_f1600_x1_avx512.decode_802
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_809 sha3_keccak_f1600_x1_avx512.decode_809
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_816 sha3_keccak_f1600_x1_avx512.decode_816
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_822 sha3_keccak_f1600_x1_avx512.decode_822
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_828 sha3_keccak_f1600_x1_avx512.decode_828
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_834 sha3_keccak_f1600_x1_avx512.decode_834
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_840 sha3_keccak_f1600_x1_avx512.decode_840
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_846 sha3_keccak_f1600_x1_avx512.decode_846
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_853 sha3_keccak_f1600_x1_avx512.decode_853
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_860 sha3_keccak_f1600_x1_avx512.decode_860
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_867 sha3_keccak_f1600_x1_avx512.decode_867
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_874 sha3_keccak_f1600_x1_avx512.decode_874
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_881 sha3_keccak_f1600_x1_avx512.decode_881
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_885 sha3_keccak_f1600_x1_avx512.decode_885
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_891 sha3_keccak_f1600_x1_avx512.decode_891
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_898 sha3_keccak_f1600_x1_avx512.decode_898
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_905 sha3_keccak_f1600_x1_avx512.decode_905
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_912 sha3_keccak_f1600_x1_avx512.decode_912
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_919 sha3_keccak_f1600_x1_avx512.decode_919
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_926 sha3_keccak_f1600_x1_avx512.decode_926
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_930 sha3_keccak_f1600_x1_avx512.decode_930
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_934 sha3_keccak_f1600_x1_avx512.decode_934
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_940 sha3_keccak_f1600_x1_avx512.decode_940
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_944 sha3_keccak_f1600_x1_avx512.decode_944
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_948 sha3_keccak_f1600_x1_avx512.decode_948
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_954 sha3_keccak_f1600_x1_avx512.decode_954
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_960 sha3_keccak_f1600_x1_avx512.decode_960
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_966 sha3_keccak_f1600_x1_avx512.decode_966
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_972 sha3_keccak_f1600_x1_avx512.decode_972
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_976 sha3_keccak_f1600_x1_avx512.decode_976
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_981 sha3_keccak_f1600_x1_avx512.decode_981
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_987 sha3_keccak_f1600_x1_avx512.decode_987
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_993 sha3_keccak_f1600_x1_avx512.decode_993
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_999 sha3_keccak_f1600_x1_avx512.decode_999
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1005 sha3_keccak_f1600_x1_avx512.decode_1005
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1011 sha3_keccak_f1600_x1_avx512.decode_1011
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1017 sha3_keccak_f1600_x1_avx512.decode_1017
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1023 sha3_keccak_f1600_x1_avx512.decode_1023
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1029 sha3_keccak_f1600_x1_avx512.decode_1029
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1035 sha3_keccak_f1600_x1_avx512.decode_1035
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1039 sha3_keccak_f1600_x1_avx512.decode_1039
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1045 sha3_keccak_f1600_x1_avx512.decode_1045
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1051 sha3_keccak_f1600_x1_avx512.decode_1051
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1057 sha3_keccak_f1600_x1_avx512.decode_1057
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1061 sha3_keccak_f1600_x1_avx512.decode_1061
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1065 sha3_keccak_f1600_x1_avx512.decode_1065
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1071 sha3_keccak_f1600_x1_avx512.decode_1071
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1075 sha3_keccak_f1600_x1_avx512.decode_1075
    (.nil 1074))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Offsets 1080 to 1387. -/
def sha3_keccak_f1600_x1_avx512_2 : List instruction := [
  VMOVQ (InMem M64 (Ea 7 none 0)) (VecReg 0 V128),
  VMOVQ (InMem M64 (Ea 7 none 8)) (VecReg 1 V128),
  VMOVQ (InMem M64 (Ea 7 none 16))
    (VecReg 2 V128),
  VMOVQ (InMem M64 (Ea 7 none 24))
    (VecReg 3 V128),
  VMOVQ (InMem M64 (Ea 7 none 32))
    (VecReg 4 V128),
  VMOVQ (InMem M64 (Ea 7 none 40))
    (VecReg 5 V128),
  VMOVQ (InMem M64 (Ea 7 none 48))
    (VecReg 6 V128),
  VMOVQ (InMem M64 (Ea 7 none 56))
    (VecReg 7 V128),
  VMOVQ (InMem M64 (Ea 7 none 64))
    (VecReg 8 V128),
  VMOVQ (InMem M64 (Ea 7 none 72))
    (VecReg 9 V128),
  VMOVQ (InMem M64 (Ea 7 none 80))
    (VecReg 10 V128),
  VMOVQ (InMem M64 (Ea 7 none 88))
    (VecReg 11 V128),
  VMOVQ (InMem M64 (Ea 7 none 96))
    (VecReg 12 V128),
  VMOVQ (InMem M64 (Ea 7 none 104))
    (VecReg 13 V128),
  VMOVQ (InMem M64 (Ea 7 none 112))
    (VecReg 14 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 16 V128),
  VMOVQ (InMem M64 (Ea 7 none 120))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 17 V128),
  VMOVQ (InMem M64 (Ea 7 none 128))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 18 V128),
  VMOVQ (InMem M64 (Ea 7 none 136))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 19 V128),
  VMOVQ (InMem M64 (Ea 7 none 144))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 20 V128),
  VMOVQ (InMem M64 (Ea 7 none 152))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 21 V128),
  VMOVQ (InMem M64 (Ea 7 none 160))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 22 V128),
  VMOVQ (InMem M64 (Ea 7 none 168))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 23 V128),
  VMOVQ (InMem M64 (Ea 7 none 176))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 24 V128),
  VMOVQ (InMem M64 (Ea 7 none 184))
    (VecReg 15 V128),
  VMOVDQA64 (VecReg 15 V128) (VecReg 25 V128),
  VMOVQ (InMem M64 (Ea 7 none 192))
    (VecReg 15 V128),
  VPXORQ (VecReg 16 V128) (VecReg 16 V128)
    (VecReg 16 V128),
  VPXORQ (VecReg 17 V128) (VecReg 17 V128)
    (VecReg 17 V128),
  VPXORQ (VecReg 18 V128) (VecReg 18 V128)
    (VecReg 18 V128),
  VPXORQ (VecReg 19 V128) (VecReg 19 V128)
    (VecReg 19 V128),
  VPXORQ (VecReg 20 V128) (VecReg 20 V128)
    (VecReg 20 V128),
  VPXORQ (VecReg 21 V128) (VecReg 21 V128)
    (VecReg 21 V128),
  VPXORQ (VecReg 22 V128) (VecReg 22 V128)
    (VecReg 22 V128),
  VPXORQ (VecReg 23 V128) (VecReg 23 V128)
    (VecReg 23 V128),
  VPXORQ (VecReg 24 V128) (VecReg 24 V128)
    (VecReg 24 V128),
  VPXORQ (VecReg 25 V128) (VecReg 25 V128)
    (VecReg 25 V128),
  VPXORQ (VecReg 26 V128) (VecReg 26 V128)
    (VecReg 26 V128),
  VPXORQ (VecReg 27 V128) (VecReg 27 V128)
    (VecReg 27 V128),
  VPXORQ (VecReg 28 V128) (VecReg 28 V128)
    (VecReg 28 V128),
  VPXORQ (VecReg 29 V128) (VecReg 29 V128)
    (VecReg 29 V128),
  VPXORQ (VecReg 30 V128) (VecReg 30 V128)
    (VecReg 30 V128),
  VPXORQ (VecReg 31 V128) (VecReg 31 V128)
    (VecReg 31 V128)]

theorem sha3_keccak_f1600_x1_avx512_2_decoded :
    straight_decoded sha3_keccak_f1600_x1_avx512_tmc 1080 sha3_keccak_f1600_x1_avx512_2 1387 :=
  .cons sha3_keccak_f1600_x1_avx512.after_pad_1084 sha3_keccak_f1600_x1_avx512.decode_1084
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1088 sha3_keccak_f1600_x1_avx512.decode_1088
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1093 sha3_keccak_f1600_x1_avx512.decode_1093
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1098 sha3_keccak_f1600_x1_avx512.decode_1098
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1103 sha3_keccak_f1600_x1_avx512.decode_1103
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1108 sha3_keccak_f1600_x1_avx512.decode_1108
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1113 sha3_keccak_f1600_x1_avx512.decode_1113
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1118 sha3_keccak_f1600_x1_avx512.decode_1118
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1123 sha3_keccak_f1600_x1_avx512.decode_1123
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1128 sha3_keccak_f1600_x1_avx512.decode_1128
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1133 sha3_keccak_f1600_x1_avx512.decode_1133
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1138 sha3_keccak_f1600_x1_avx512.decode_1138
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1143 sha3_keccak_f1600_x1_avx512.decode_1143
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1148 sha3_keccak_f1600_x1_avx512.decode_1148
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1153 sha3_keccak_f1600_x1_avx512.decode_1153
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1158 sha3_keccak_f1600_x1_avx512.decode_1158
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1164 sha3_keccak_f1600_x1_avx512.decode_1164
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1169 sha3_keccak_f1600_x1_avx512.decode_1169
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1175 sha3_keccak_f1600_x1_avx512.decode_1175
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1183 sha3_keccak_f1600_x1_avx512.decode_1183
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1189 sha3_keccak_f1600_x1_avx512.decode_1189
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1197 sha3_keccak_f1600_x1_avx512.decode_1197
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1203 sha3_keccak_f1600_x1_avx512.decode_1203
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1211 sha3_keccak_f1600_x1_avx512.decode_1211
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1217 sha3_keccak_f1600_x1_avx512.decode_1217
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1225 sha3_keccak_f1600_x1_avx512.decode_1225
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1231 sha3_keccak_f1600_x1_avx512.decode_1231
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1239 sha3_keccak_f1600_x1_avx512.decode_1239
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1245 sha3_keccak_f1600_x1_avx512.decode_1245
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1253 sha3_keccak_f1600_x1_avx512.decode_1253
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1259 sha3_keccak_f1600_x1_avx512.decode_1259
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1267 sha3_keccak_f1600_x1_avx512.decode_1267
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1273 sha3_keccak_f1600_x1_avx512.decode_1273
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1281 sha3_keccak_f1600_x1_avx512.decode_1281
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1287 sha3_keccak_f1600_x1_avx512.decode_1287
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1295 sha3_keccak_f1600_x1_avx512.decode_1295
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1301 sha3_keccak_f1600_x1_avx512.decode_1301
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1307 sha3_keccak_f1600_x1_avx512.decode_1307
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1313 sha3_keccak_f1600_x1_avx512.decode_1313
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1319 sha3_keccak_f1600_x1_avx512.decode_1319
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1325 sha3_keccak_f1600_x1_avx512.decode_1325
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1331 sha3_keccak_f1600_x1_avx512.decode_1331
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1337 sha3_keccak_f1600_x1_avx512.decode_1337
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1343 sha3_keccak_f1600_x1_avx512.decode_1343
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1349 sha3_keccak_f1600_x1_avx512.decode_1349
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1355 sha3_keccak_f1600_x1_avx512.decode_1355
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1361 sha3_keccak_f1600_x1_avx512.decode_1361
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1367 sha3_keccak_f1600_x1_avx512.decode_1367
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1373 sha3_keccak_f1600_x1_avx512.decode_1373
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1379 sha3_keccak_f1600_x1_avx512.decode_1379
    (.cons sha3_keccak_f1600_x1_avx512.after_pad_1385 sha3_keccak_f1600_x1_avx512.decode_1385
    (.nil 1387)))))))))))))))))))))))))))))))))))))))))))))))))))

end FrodoAsm.X86
