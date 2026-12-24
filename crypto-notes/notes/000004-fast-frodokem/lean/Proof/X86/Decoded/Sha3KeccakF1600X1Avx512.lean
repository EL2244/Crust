import Gen.X86.Sha3KeccakF1600X1Avx512
import Proof.X86.DecodeAppend

/-!
# `sha3_keccak_f1600_x1_avx512`: decoding

What each instruction of the one-state AVX-512VL Keccak-f[1600] between its landing pad and its
return decodes to. Lean checks each `decode_k` by running the decoder, and each `after_pad_k`
against the bytes of `Gen/X86/Sha3KeccakF1600X1Avx512.lean`.

The doc line of `decode_k` gives the instruction at offset `k`. `after_pad_k` places the bytes at
offset `k - 4` of the code after the landing pad.
-/

namespace FrodoAsm.X86

namespace sha3_keccak_f1600_x1_avx512

/-- The instruction at offset 4. -/
theorem decode_4 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x07]
      (VMOVQ (VecReg 0 V128)
        (InMem M64 (Ea 7 none 0))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_4 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 0).take 4 = [0xc5, 0xfa, 0x7e, 0x07] := by
  decide +kernel

/-- The instruction at offset 8. -/
theorem decode_8 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x4f, 0x08]
      (VMOVQ (VecReg 1 V128)
        (InMem M64 (Ea 7 none 8))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_8 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 4).take 5 = [0xc5, 0xfa, 0x7e, 0x4f, 0x08] := by
  decide +kernel

/-- The instruction at offset 13. -/
theorem decode_13 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x57, 0x10]
      (VMOVQ (VecReg 2 V128)
        (InMem M64 (Ea 7 none 16))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_13 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 9).take 5 = [0xc5, 0xfa, 0x7e, 0x57, 0x10] := by
  decide +kernel

/-- The instruction at offset 18. -/
theorem decode_18 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x5f, 0x18]
      (VMOVQ (VecReg 3 V128)
        (InMem M64 (Ea 7 none 24))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_18 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 14).take 5 = [0xc5, 0xfa, 0x7e, 0x5f, 0x18] := by
  decide +kernel

/-- The instruction at offset 23. -/
theorem decode_23 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x67, 0x20]
      (VMOVQ (VecReg 4 V128)
        (InMem M64 (Ea 7 none 32))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_23 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 19).take 5 = [0xc5, 0xfa, 0x7e, 0x67, 0x20] := by
  decide +kernel

/-- The instruction at offset 28. -/
theorem decode_28 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x6f, 0x28]
      (VMOVQ (VecReg 5 V128)
        (InMem M64 (Ea 7 none 40))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_28 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 24).take 5 = [0xc5, 0xfa, 0x7e, 0x6f, 0x28] := by
  decide +kernel

/-- The instruction at offset 33. -/
theorem decode_33 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x77, 0x30]
      (VMOVQ (VecReg 6 V128)
        (InMem M64 (Ea 7 none 48))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_33 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 29).take 5 = [0xc5, 0xfa, 0x7e, 0x77, 0x30] := by
  decide +kernel

/-- The instruction at offset 38. -/
theorem decode_38 :
    decodes_to [0xc5, 0xfa, 0x7e, 0x7f, 0x38]
      (VMOVQ (VecReg 7 V128)
        (InMem M64 (Ea 7 none 56))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_38 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 34).take 5 = [0xc5, 0xfa, 0x7e, 0x7f, 0x38] := by
  decide +kernel

/-- The instruction at offset 43. -/
theorem decode_43 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x47, 0x40]
      (VMOVQ (VecReg 8 V128)
        (InMem M64 (Ea 7 none 64))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_43 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 39).take 5 = [0xc5, 0x7a, 0x7e, 0x47, 0x40] := by
  decide +kernel

/-- The instruction at offset 48. -/
theorem decode_48 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x4f, 0x48]
      (VMOVQ (VecReg 9 V128)
        (InMem M64 (Ea 7 none 72))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_48 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 44).take 5 = [0xc5, 0x7a, 0x7e, 0x4f, 0x48] := by
  decide +kernel

/-- The instruction at offset 53. -/
theorem decode_53 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x57, 0x50]
      (VMOVQ (VecReg 10 V128)
        (InMem M64 (Ea 7 none 80))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_53 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 49).take 5 = [0xc5, 0x7a, 0x7e, 0x57, 0x50] := by
  decide +kernel

/-- The instruction at offset 58. -/
theorem decode_58 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x5f, 0x58]
      (VMOVQ (VecReg 11 V128)
        (InMem M64 (Ea 7 none 88))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_58 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 54).take 5 = [0xc5, 0x7a, 0x7e, 0x5f, 0x58] := by
  decide +kernel

/-- The instruction at offset 63. -/
theorem decode_63 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x67, 0x60]
      (VMOVQ (VecReg 12 V128)
        (InMem M64 (Ea 7 none 96))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_63 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 59).take 5 = [0xc5, 0x7a, 0x7e, 0x67, 0x60] := by
  decide +kernel

/-- The instruction at offset 68. -/
theorem decode_68 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x6f, 0x68]
      (VMOVQ (VecReg 13 V128)
        (InMem M64 (Ea 7 none 104))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_68 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 64).take 5 = [0xc5, 0x7a, 0x7e, 0x6f, 0x68] := by
  decide +kernel

/-- The instruction at offset 73. -/
theorem decode_73 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x77, 0x70]
      (VMOVQ (VecReg 14 V128)
        (InMem M64 (Ea 7 none 112))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_73 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 69).take 5 = [0xc5, 0x7a, 0x7e, 0x77, 0x70] := by
  decide +kernel

/-- The instruction at offset 78. -/
theorem decode_78 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x7f, 0x78]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 120))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_78 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 74).take 5 = [0xc5, 0x7a, 0x7e, 0x7f, 0x78] := by
  decide +kernel

/-- The instruction at offset 83. -/
theorem decode_83 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xc7]
    (VMOVDQA64 (VecReg 16 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_83 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 79).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xc7] := by
  decide +kernel

/-- The instruction at offset 89. -/
theorem decode_89 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0x80, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 128))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_89 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 85).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0x80, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 97. -/
theorem decode_97 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xcf]
    (VMOVDQA64 (VecReg 17 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_97 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 93).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xcf] := by
  decide +kernel

/-- The instruction at offset 103. -/
theorem decode_103 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0x88, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 136))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_103 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 99).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0x88, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 111. -/
theorem decode_111 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xd7]
    (VMOVDQA64 (VecReg 18 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_111 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 107).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xd7] := by
  decide +kernel

/-- The instruction at offset 117. -/
theorem decode_117 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0x90, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 144))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_117 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 113).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0x90, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 125. -/
theorem decode_125 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xdf]
    (VMOVDQA64 (VecReg 19 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_125 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 121).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xdf] := by
  decide +kernel

/-- The instruction at offset 131. -/
theorem decode_131 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0x98, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 152))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_131 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 127).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0x98, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 139. -/
theorem decode_139 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xe7]
    (VMOVDQA64 (VecReg 20 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_139 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 135).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xe7] := by
  decide +kernel

/-- The instruction at offset 145. -/
theorem decode_145 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0xa0, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 160))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_145 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 141).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0xa0, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 153. -/
theorem decode_153 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xef]
    (VMOVDQA64 (VecReg 21 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_153 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 149).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xef] := by
  decide +kernel

/-- The instruction at offset 159. -/
theorem decode_159 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0xa8, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 168))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_159 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 155).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0xa8, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 167. -/
theorem decode_167 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xf7]
    (VMOVDQA64 (VecReg 22 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_167 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 163).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xf7] := by
  decide +kernel

/-- The instruction at offset 173. -/
theorem decode_173 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0xb0, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 176))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_173 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 169).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0xb0, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 181. -/
theorem decode_181 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xff]
    (VMOVDQA64 (VecReg 23 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_181 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 177).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xff] := by
  decide +kernel

/-- The instruction at offset 187. -/
theorem decode_187 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0xb8, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 184))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_187 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 183).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0xb8, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 195. -/
theorem decode_195 : decodes_to [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xc7]
    (VMOVDQA64 (VecReg 24 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_195 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 191).take 6 = [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xc7] := by
  decide +kernel

/-- The instruction at offset 201. -/
theorem decode_201 :
    decodes_to [0xc5, 0x7a, 0x7e, 0xbf, 0xc0, 0x00, 0x00, 0x00]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 7 none 192))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_201 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 197).take 8 = [0xc5, 0x7a, 0x7e, 0xbf, 0xc0, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 209. -/
theorem decode_209 : decodes_to [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xcf]
    (VMOVDQA64 (VecReg 25 V128) (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_209 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 205).take 6 = [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xcf] := by
  decide +kernel

/-- The instruction at offset 215. -/
theorem decode_215 : decodes_to [0xb8, 0x18, 0x00, 0x00, 0x00]
    (MOV (GenReg 0 G32) (Imm32 24)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_215 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 211).take 5 = [0xb8, 0x18, 0x00, 0x00, 0x00] := by
  decide +kernel

/-- The instruction at offset 220. -/
theorem decode_220 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xd0]
    (VMOVDQA64 (VecReg 26 V128) (VecReg 0 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_220 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 216).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xd0] := by
  decide +kernel

/-- The instruction at offset 226. -/
theorem decode_226 :
    decodes_to [0x62, 0x43, 0xd5, 0x08, 0x25, 0xd2, 0x96]
      (VPTERNLOGQ (VecReg 26 V128) (VecReg 5 V128)
        (VecReg 10 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_226 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 222).take 7 = [0x62, 0x43, 0xd5, 0x08, 0x25, 0xd2,
      0x96] := by
  decide +kernel

/-- The instruction at offset 233. -/
theorem decode_233 :
    decodes_to [0x62, 0x23, 0xfd, 0x00, 0x25, 0xd5, 0x96]
      (VPTERNLOGQ (VecReg 26 V128) (VecReg 16 V128)
        (VecReg 21 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_233 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 229).take 7 = [0x62, 0x23, 0xfd, 0x00, 0x25, 0xd5,
      0x96] := by
  decide +kernel

/-- The instruction at offset 240. -/
theorem decode_240 : decodes_to [0xc5, 0x79, 0x6f, 0xf9]
    (VMOVDQA (VecReg 15 V128) (VecReg 1 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_240 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 236).take 4 = [0xc5, 0x79, 0x6f, 0xf9] := by
  decide +kernel

/-- The instruction at offset 244. -/
theorem decode_244 :
    decodes_to [0x62, 0x53, 0xcd, 0x08, 0x25, 0xfb, 0x96]
      (VPTERNLOGQ (VecReg 15 V128) (VecReg 6 V128)
        (VecReg 11 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_244 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 240).take 7 = [0x62, 0x53, 0xcd, 0x08, 0x25, 0xfb,
      0x96] := by
  decide +kernel

/-- The instruction at offset 251. -/
theorem decode_251 :
    decodes_to [0x62, 0x33, 0xf5, 0x00, 0x25, 0xfe, 0x96]
      (VPTERNLOGQ (VecReg 15 V128) (VecReg 17 V128)
        (VecReg 22 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_251 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 247).take 7 = [0x62, 0x33, 0xf5, 0x00, 0x25, 0xfe,
      0x96] := by
  decide +kernel

/-- The instruction at offset 258. -/
theorem decode_258 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xda]
    (VMOVDQA64 (VecReg 27 V128) (VecReg 2 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_258 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 254).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xda] := by
  decide +kernel

/-- The instruction at offset 264. -/
theorem decode_264 :
    decodes_to [0x62, 0x43, 0xc5, 0x08, 0x25, 0xdc, 0x96]
      (VPTERNLOGQ (VecReg 27 V128) (VecReg 7 V128)
        (VecReg 12 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_264 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 260).take 7 = [0x62, 0x43, 0xc5, 0x08, 0x25, 0xdc,
      0x96] := by
  decide +kernel

/-- The instruction at offset 271. -/
theorem decode_271 :
    decodes_to [0x62, 0x23, 0xed, 0x00, 0x25, 0xdf, 0x96]
      (VPTERNLOGQ (VecReg 27 V128) (VecReg 18 V128)
        (VecReg 23 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_271 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 267).take 7 = [0x62, 0x23, 0xed, 0x00, 0x25, 0xdf,
      0x96] := by
  decide +kernel

/-- The instruction at offset 278. -/
theorem decode_278 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xe3]
    (VMOVDQA64 (VecReg 28 V128) (VecReg 3 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_278 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 274).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xe3] := by
  decide +kernel

/-- The instruction at offset 284. -/
theorem decode_284 :
    decodes_to [0x62, 0x43, 0xbd, 0x08, 0x25, 0xe5, 0x96]
      (VPTERNLOGQ (VecReg 28 V128) (VecReg 8 V128)
        (VecReg 13 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_284 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 280).take 7 = [0x62, 0x43, 0xbd, 0x08, 0x25, 0xe5,
      0x96] := by
  decide +kernel

/-- The instruction at offset 291. -/
theorem decode_291 :
    decodes_to [0x62, 0x03, 0xe5, 0x00, 0x25, 0xe0, 0x96]
      (VPTERNLOGQ (VecReg 28 V128) (VecReg 19 V128)
        (VecReg 24 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_291 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 287).take 7 = [0x62, 0x03, 0xe5, 0x00, 0x25, 0xe0,
      0x96] := by
  decide +kernel

/-- The instruction at offset 298. -/
theorem decode_298 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xec]
    (VMOVDQA64 (VecReg 29 V128) (VecReg 4 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_298 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 294).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xec] := by
  decide +kernel

/-- The instruction at offset 304. -/
theorem decode_304 :
    decodes_to [0x62, 0x43, 0xb5, 0x08, 0x25, 0xee, 0x96]
      (VPTERNLOGQ (VecReg 29 V128) (VecReg 9 V128)
        (VecReg 14 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_304 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 300).take 7 = [0x62, 0x43, 0xb5, 0x08, 0x25, 0xee,
      0x96] := by
  decide +kernel

/-- The instruction at offset 311. -/
theorem decode_311 :
    decodes_to [0x62, 0x03, 0xdd, 0x00, 0x25, 0xe9, 0x96]
      (VPTERNLOGQ (VecReg 29 V128) (VecReg 20 V128)
        (VecReg 25 V128) (Imm8 150)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_311 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 307).take 7 = [0x62, 0x03, 0xdd, 0x00, 0x25, 0xe9,
      0x96] := by
  decide +kernel

/-- The instruction at offset 318. -/
theorem decode_318 : decodes_to [0x62, 0xd1, 0x8d, 0x00, 0x72, 0xcf, 0x01]
    (VPROLQ (VecReg 30 V128) (VecReg 15 V128) (Imm8 1)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_318 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 314).take 7 = [0x62, 0xd1, 0x8d, 0x00, 0x72, 0xcf,
      0x01] := by
  decide +kernel

/-- The instruction at offset 325. -/
theorem decode_325 :
    decodes_to [0x62, 0x01, 0x8d, 0x00, 0xef, 0xf5]
      (VPXORQ (VecReg 30 V128) (VecReg 30 V128)
        (VecReg 29 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_325 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 321).take 6 = [0x62, 0x01, 0x8d, 0x00, 0xef, 0xf5] := by
  decide +kernel

/-- The instruction at offset 331. -/
theorem decode_331 : decodes_to [0x62, 0x91, 0x85, 0x00, 0x72, 0xcb, 0x01]
    (VPROLQ (VecReg 31 V128) (VecReg 27 V128) (Imm8 1)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_331 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 327).take 7 = [0x62, 0x91, 0x85, 0x00, 0x72, 0xcb,
      0x01] := by
  decide +kernel

/-- The instruction at offset 338. -/
theorem decode_338 :
    decodes_to [0x62, 0x01, 0x85, 0x00, 0xef, 0xfa]
      (VPXORQ (VecReg 31 V128) (VecReg 31 V128)
        (VecReg 26 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_338 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 334).take 6 = [0x62, 0x01, 0x85, 0x00, 0xef, 0xfa] := by
  decide +kernel

/-- The instruction at offset 344. -/
theorem decode_344 : decodes_to [0x62, 0x91, 0xad, 0x00, 0x72, 0xca, 0x01]
    (VPROLQ (VecReg 26 V128) (VecReg 26 V128) (Imm8 1)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_344 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 340).take 7 = [0x62, 0x91, 0xad, 0x00, 0x72, 0xca,
      0x01] := by
  decide +kernel

/-- The instruction at offset 351. -/
theorem decode_351 :
    decodes_to [0x62, 0x01, 0xad, 0x00, 0xef, 0xd4]
      (VPXORQ (VecReg 26 V128) (VecReg 26 V128)
        (VecReg 28 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_351 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 347).take 6 = [0x62, 0x01, 0xad, 0x00, 0xef, 0xd4] := by
  decide +kernel

/-- The instruction at offset 357. -/
theorem decode_357 : decodes_to [0x62, 0x91, 0x95, 0x00, 0x72, 0xcd, 0x01]
    (VPROLQ (VecReg 29 V128) (VecReg 29 V128) (Imm8 1)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_357 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 353).take 7 = [0x62, 0x91, 0x95, 0x00, 0x72, 0xcd,
      0x01] := by
  decide +kernel

/-- The instruction at offset 364. -/
theorem decode_364 :
    decodes_to [0x62, 0x01, 0x95, 0x00, 0xef, 0xeb]
      (VPXORQ (VecReg 29 V128) (VecReg 29 V128)
        (VecReg 27 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_364 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 360).take 6 = [0x62, 0x01, 0x95, 0x00, 0xef, 0xeb] := by
  decide +kernel

/-- The instruction at offset 370. -/
theorem decode_370 : decodes_to [0x62, 0x91, 0x9d, 0x00, 0x72, 0xcc, 0x01]
    (VPROLQ (VecReg 28 V128) (VecReg 28 V128) (Imm8 1)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_370 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 366).take 7 = [0x62, 0x91, 0x9d, 0x00, 0x72, 0xcc,
      0x01] := by
  decide +kernel

/-- The instruction at offset 377. -/
theorem decode_377 :
    decodes_to [0x62, 0x41, 0x9d, 0x00, 0xef, 0xe7]
      (VPXORQ (VecReg 28 V128) (VecReg 28 V128)
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_377 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 373).take 6 = [0x62, 0x41, 0x9d, 0x00, 0xef, 0xe7] := by
  decide +kernel

/-- The instruction at offset 383. -/
theorem decode_383 :
    decodes_to [0x62, 0x91, 0xfd, 0x08, 0xef, 0xc6]
      (VPXORQ (VecReg 0 V128) (VecReg 0 V128)
        (VecReg 30 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_383 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 379).take 6 = [0x62, 0x91, 0xfd, 0x08, 0xef, 0xc6] := by
  decide +kernel

/-- The instruction at offset 389. -/
theorem decode_389 :
    decodes_to [0x62, 0x91, 0xcd, 0x08, 0xef, 0xf7]
      (VPXORQ (VecReg 6 V128) (VecReg 6 V128)
        (VecReg 31 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_389 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 385).take 6 = [0x62, 0x91, 0xcd, 0x08, 0xef, 0xf7] := by
  decide +kernel

/-- The instruction at offset 395. -/
theorem decode_395 :
    decodes_to [0x62, 0x11, 0x9d, 0x08, 0xef, 0xe4]
      (VPXORQ (VecReg 12 V128) (VecReg 12 V128)
        (VecReg 28 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_395 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 391).take 6 = [0x62, 0x11, 0x9d, 0x08, 0xef, 0xe4] := by
  decide +kernel

/-- The instruction at offset 401. -/
theorem decode_401 :
    decodes_to [0x62, 0x81, 0xe5, 0x00, 0xef, 0xdd]
      (VPXORQ (VecReg 19 V128) (VecReg 19 V128)
        (VecReg 29 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_401 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 397).take 6 = [0x62, 0x81, 0xe5, 0x00, 0xef, 0xdd] := by
  decide +kernel

/-- The instruction at offset 407. -/
theorem decode_407 :
    decodes_to [0x62, 0x01, 0xb5, 0x00, 0xef, 0xca]
      (VPXORQ (VecReg 25 V128) (VecReg 25 V128)
        (VecReg 26 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_407 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 403).take 6 = [0x62, 0x01, 0xb5, 0x00, 0xef, 0xca] := by
  decide +kernel

/-- The instruction at offset 413. -/
theorem decode_413 : decodes_to [0x62, 0xf1, 0xcd, 0x08, 0x72, 0xce, 0x2c]
    (VPROLQ (VecReg 6 V128) (VecReg 6 V128) (Imm8 44)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_413 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 409).take 7 = [0x62, 0xf1, 0xcd, 0x08, 0x72, 0xce,
      0x2c] := by
  decide +kernel

/-- The instruction at offset 420. -/
theorem decode_420 :
    decodes_to [0x62, 0xd1, 0x9d, 0x08, 0x72, 0xcc, 0x2b]
      (VPROLQ (VecReg 12 V128) (VecReg 12 V128)
        (Imm8 43)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_420 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 416).take 7 = [0x62, 0xd1, 0x9d, 0x08, 0x72, 0xcc,
      0x2b] := by
  decide +kernel

/-- The instruction at offset 427. -/
theorem decode_427 :
    decodes_to [0x62, 0xb1, 0xe5, 0x00, 0x72, 0xcb, 0x15]
      (VPROLQ (VecReg 19 V128) (VecReg 19 V128)
        (Imm8 21)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_427 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 423).take 7 = [0x62, 0xb1, 0xe5, 0x00, 0x72, 0xcb,
      0x15] := by
  decide +kernel

/-- The instruction at offset 434. -/
theorem decode_434 :
    decodes_to [0x62, 0x91, 0xb5, 0x00, 0x72, 0xc9, 0x0e]
      (VPROLQ (VecReg 25 V128) (VecReg 25 V128)
        (Imm8 14)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_434 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 430).take 7 = [0x62, 0x91, 0xb5, 0x00, 0x72, 0xc9,
      0x0e] := by
  decide +kernel

/-- The instruction at offset 441. -/
theorem decode_441 : decodes_to [0xc5, 0x79, 0x6f, 0xf8]
    (VMOVDQA (VecReg 15 V128) (VecReg 0 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_441 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 437).take 4 = [0xc5, 0x79, 0x6f, 0xf8] := by
  decide +kernel

/-- The instruction at offset 445. -/
theorem decode_445 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xde]
    (VMOVDQA64 (VecReg 27 V128) (VecReg 6 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_445 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 441).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xde] := by
  decide +kernel

/-- The instruction at offset 451. -/
theorem decode_451 :
    decodes_to [0x62, 0xd3, 0xcd, 0x08, 0x25, 0xc4, 0xd2]
      (VPTERNLOGQ (VecReg 0 V128) (VecReg 6 V128)
        (VecReg 12 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_451 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 447).take 7 = [0x62, 0xd3, 0xcd, 0x08, 0x25, 0xc4,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 458. -/
theorem decode_458 :
    decodes_to [0x62, 0xb3, 0x9d, 0x08, 0x25, 0xf3, 0xd2]
      (VPTERNLOGQ (VecReg 6 V128) (VecReg 12 V128)
        (VecReg 19 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_458 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 454).take 7 = [0x62, 0xb3, 0x9d, 0x08, 0x25, 0xf3,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 465. -/
theorem decode_465 :
    decodes_to [0x62, 0x13, 0xe5, 0x00, 0x25, 0xe1, 0xd2]
      (VPTERNLOGQ (VecReg 12 V128) (VecReg 19 V128)
        (VecReg 25 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_465 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 461).take 7 = [0x62, 0x13, 0xe5, 0x00, 0x25, 0xe1,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 472. -/
theorem decode_472 :
    decodes_to [0x62, 0xc3, 0xb5, 0x00, 0x25, 0xdf, 0xd2]
      (VPTERNLOGQ (VecReg 19 V128) (VecReg 25 V128)
        (VecReg 15 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_472 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 468).take 7 = [0x62, 0xc3, 0xb5, 0x00, 0x25, 0xdf,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 479. -/
theorem decode_479 :
    decodes_to [0x62, 0x03, 0x85, 0x08, 0x25, 0xcb, 0xd2]
      (VPTERNLOGQ (VecReg 25 V128) (VecReg 15 V128)
        (VecReg 27 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_479 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 475).take 7 = [0x62, 0x03, 0x85, 0x08, 0x25, 0xcb,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 486. -/
theorem decode_486 :
    decodes_to [0x62, 0x91, 0xe5, 0x08, 0xef, 0xdd]
      (VPXORQ (VecReg 3 V128) (VecReg 3 V128)
        (VecReg 29 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_486 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 482).take 6 = [0x62, 0x91, 0xe5, 0x08, 0xef, 0xdd] := by
  decide +kernel

/-- The instruction at offset 492. -/
theorem decode_492 :
    decodes_to [0x62, 0x11, 0xb5, 0x08, 0xef, 0xca]
      (VPXORQ (VecReg 9 V128) (VecReg 9 V128)
        (VecReg 26 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_492 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 488).take 6 = [0x62, 0x11, 0xb5, 0x08, 0xef, 0xca] := by
  decide +kernel

/-- The instruction at offset 498. -/
theorem decode_498 :
    decodes_to [0x62, 0x11, 0xad, 0x08, 0xef, 0xd6]
      (VPXORQ (VecReg 10 V128) (VecReg 10 V128)
        (VecReg 30 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_498 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 494).take 6 = [0x62, 0x11, 0xad, 0x08, 0xef, 0xd6] := by
  decide +kernel

/-- The instruction at offset 504. -/
theorem decode_504 :
    decodes_to [0x62, 0x81, 0xf5, 0x00, 0xef, 0xcf]
      (VPXORQ (VecReg 17 V128) (VecReg 17 V128)
        (VecReg 31 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_504 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 500).take 6 = [0x62, 0x81, 0xf5, 0x00, 0xef, 0xcf] := by
  decide +kernel

/-- The instruction at offset 510. -/
theorem decode_510 :
    decodes_to [0x62, 0x81, 0xc5, 0x00, 0xef, 0xfc]
      (VPXORQ (VecReg 23 V128) (VecReg 23 V128)
        (VecReg 28 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_510 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 506).take 6 = [0x62, 0x81, 0xc5, 0x00, 0xef, 0xfc] := by
  decide +kernel

/-- The instruction at offset 516. -/
theorem decode_516 : decodes_to [0x62, 0xf1, 0xe5, 0x08, 0x72, 0xcb, 0x1c]
    (VPROLQ (VecReg 3 V128) (VecReg 3 V128) (Imm8 28)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_516 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 512).take 7 = [0x62, 0xf1, 0xe5, 0x08, 0x72, 0xcb,
      0x1c] := by
  decide +kernel

/-- The instruction at offset 523. -/
theorem decode_523 : decodes_to [0x62, 0xd1, 0xb5, 0x08, 0x72, 0xc9, 0x14]
    (VPROLQ (VecReg 9 V128) (VecReg 9 V128) (Imm8 20)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_523 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 519).take 7 = [0x62, 0xd1, 0xb5, 0x08, 0x72, 0xc9,
      0x14] := by
  decide +kernel

/-- The instruction at offset 530. -/
theorem decode_530 : decodes_to [0x62, 0xd1, 0xad, 0x08, 0x72, 0xca, 0x03]
    (VPROLQ (VecReg 10 V128) (VecReg 10 V128) (Imm8 3)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_530 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 526).take 7 = [0x62, 0xd1, 0xad, 0x08, 0x72, 0xca,
      0x03] := by
  decide +kernel

/-- The instruction at offset 537. -/
theorem decode_537 :
    decodes_to [0x62, 0xb1, 0xf5, 0x00, 0x72, 0xc9, 0x2d]
      (VPROLQ (VecReg 17 V128) (VecReg 17 V128)
        (Imm8 45)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_537 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 533).take 7 = [0x62, 0xb1, 0xf5, 0x00, 0x72, 0xc9,
      0x2d] := by
  decide +kernel

/-- The instruction at offset 544. -/
theorem decode_544 :
    decodes_to [0x62, 0xb1, 0xc5, 0x00, 0x72, 0xcf, 0x3d]
      (VPROLQ (VecReg 23 V128) (VecReg 23 V128)
        (Imm8 61)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_544 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 540).take 7 = [0x62, 0xb1, 0xc5, 0x00, 0x72, 0xcf,
      0x3d] := by
  decide +kernel

/-- The instruction at offset 551. -/
theorem decode_551 : decodes_to [0xc5, 0x79, 0x6f, 0xfb]
    (VMOVDQA (VecReg 15 V128) (VecReg 3 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_551 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 547).take 4 = [0xc5, 0x79, 0x6f, 0xfb] := by
  decide +kernel

/-- The instruction at offset 555. -/
theorem decode_555 : decodes_to [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xd9]
    (VMOVDQA64 (VecReg 27 V128) (VecReg 9 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_555 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 551).take 6 = [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xd9] := by
  decide +kernel

/-- The instruction at offset 561. -/
theorem decode_561 :
    decodes_to [0x62, 0xd3, 0xb5, 0x08, 0x25, 0xda, 0xd2]
      (VPTERNLOGQ (VecReg 3 V128) (VecReg 9 V128)
        (VecReg 10 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_561 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 557).take 7 = [0x62, 0xd3, 0xb5, 0x08, 0x25, 0xda,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 568. -/
theorem decode_568 :
    decodes_to [0x62, 0x33, 0xad, 0x08, 0x25, 0xc9, 0xd2]
      (VPTERNLOGQ (VecReg 9 V128) (VecReg 10 V128)
        (VecReg 17 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_568 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 564).take 7 = [0x62, 0x33, 0xad, 0x08, 0x25, 0xc9,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 575. -/
theorem decode_575 :
    decodes_to [0x62, 0x33, 0xf5, 0x00, 0x25, 0xd7, 0xd2]
      (VPTERNLOGQ (VecReg 10 V128) (VecReg 17 V128)
        (VecReg 23 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_575 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 571).take 7 = [0x62, 0x33, 0xf5, 0x00, 0x25, 0xd7,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 582. -/
theorem decode_582 :
    decodes_to [0x62, 0xc3, 0xc5, 0x00, 0x25, 0xcf, 0xd2]
      (VPTERNLOGQ (VecReg 17 V128) (VecReg 23 V128)
        (VecReg 15 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_582 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 578).take 7 = [0x62, 0xc3, 0xc5, 0x00, 0x25, 0xcf,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 589. -/
theorem decode_589 :
    decodes_to [0x62, 0x83, 0x85, 0x08, 0x25, 0xfb, 0xd2]
      (VPTERNLOGQ (VecReg 23 V128) (VecReg 15 V128)
        (VecReg 27 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_589 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 585).take 7 = [0x62, 0x83, 0x85, 0x08, 0x25, 0xfb,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 596. -/
theorem decode_596 :
    decodes_to [0x62, 0x91, 0xf5, 0x08, 0xef, 0xcf]
      (VPXORQ (VecReg 1 V128) (VecReg 1 V128)
        (VecReg 31 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_596 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 592).take 6 = [0x62, 0x91, 0xf5, 0x08, 0xef, 0xcf] := by
  decide +kernel

/-- The instruction at offset 602. -/
theorem decode_602 :
    decodes_to [0x62, 0x91, 0xc5, 0x08, 0xef, 0xfc]
      (VPXORQ (VecReg 7 V128) (VecReg 7 V128)
        (VecReg 28 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_602 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 598).take 6 = [0x62, 0x91, 0xc5, 0x08, 0xef, 0xfc] := by
  decide +kernel

/-- The instruction at offset 608. -/
theorem decode_608 :
    decodes_to [0x62, 0x11, 0x95, 0x08, 0xef, 0xed]
      (VPXORQ (VecReg 13 V128) (VecReg 13 V128)
        (VecReg 29 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_608 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 604).take 6 = [0x62, 0x11, 0x95, 0x08, 0xef, 0xed] := by
  decide +kernel

/-- The instruction at offset 614. -/
theorem decode_614 :
    decodes_to [0x62, 0x81, 0xdd, 0x00, 0xef, 0xe2]
      (VPXORQ (VecReg 20 V128) (VecReg 20 V128)
        (VecReg 26 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_614 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 610).take 6 = [0x62, 0x81, 0xdd, 0x00, 0xef, 0xe2] := by
  decide +kernel

/-- The instruction at offset 620. -/
theorem decode_620 :
    decodes_to [0x62, 0x81, 0xd5, 0x00, 0xef, 0xee]
      (VPXORQ (VecReg 21 V128) (VecReg 21 V128)
        (VecReg 30 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_620 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 616).take 6 = [0x62, 0x81, 0xd5, 0x00, 0xef, 0xee] := by
  decide +kernel

/-- The instruction at offset 626. -/
theorem decode_626 : decodes_to [0x62, 0xf1, 0xf5, 0x08, 0x72, 0xc9, 0x01]
    (VPROLQ (VecReg 1 V128) (VecReg 1 V128) (Imm8 1)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_626 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 622).take 7 = [0x62, 0xf1, 0xf5, 0x08, 0x72, 0xc9,
      0x01] := by
  decide +kernel

/-- The instruction at offset 633. -/
theorem decode_633 : decodes_to [0x62, 0xf1, 0xc5, 0x08, 0x72, 0xcf, 0x06]
    (VPROLQ (VecReg 7 V128) (VecReg 7 V128) (Imm8 6)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_633 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 629).take 7 = [0x62, 0xf1, 0xc5, 0x08, 0x72, 0xcf,
      0x06] := by
  decide +kernel

/-- The instruction at offset 640. -/
theorem decode_640 :
    decodes_to [0x62, 0xd1, 0x95, 0x08, 0x72, 0xcd, 0x19]
      (VPROLQ (VecReg 13 V128) (VecReg 13 V128)
        (Imm8 25)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_640 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 636).take 7 = [0x62, 0xd1, 0x95, 0x08, 0x72, 0xcd,
      0x19] := by
  decide +kernel

/-- The instruction at offset 647. -/
theorem decode_647 : decodes_to [0x62, 0xb1, 0xdd, 0x00, 0x72, 0xcc, 0x08]
    (VPROLQ (VecReg 20 V128) (VecReg 20 V128) (Imm8 8)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_647 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 643).take 7 = [0x62, 0xb1, 0xdd, 0x00, 0x72, 0xcc,
      0x08] := by
  decide +kernel

/-- The instruction at offset 654. -/
theorem decode_654 :
    decodes_to [0x62, 0xb1, 0xd5, 0x00, 0x72, 0xcd, 0x12]
      (VPROLQ (VecReg 21 V128) (VecReg 21 V128)
        (Imm8 18)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_654 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 650).take 7 = [0x62, 0xb1, 0xd5, 0x00, 0x72, 0xcd,
      0x12] := by
  decide +kernel

/-- The instruction at offset 661. -/
theorem decode_661 : decodes_to [0xc5, 0x79, 0x6f, 0xf9]
    (VMOVDQA (VecReg 15 V128) (VecReg 1 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_661 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 657).take 4 = [0xc5, 0x79, 0x6f, 0xf9] := by
  decide +kernel

/-- The instruction at offset 665. -/
theorem decode_665 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xdf]
    (VMOVDQA64 (VecReg 27 V128) (VecReg 7 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_665 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 661).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xdf] := by
  decide +kernel

/-- The instruction at offset 671. -/
theorem decode_671 :
    decodes_to [0x62, 0xd3, 0xc5, 0x08, 0x25, 0xcd, 0xd2]
      (VPTERNLOGQ (VecReg 1 V128) (VecReg 7 V128)
        (VecReg 13 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_671 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 667).take 7 = [0x62, 0xd3, 0xc5, 0x08, 0x25, 0xcd,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 678. -/
theorem decode_678 :
    decodes_to [0x62, 0xb3, 0x95, 0x08, 0x25, 0xfc, 0xd2]
      (VPTERNLOGQ (VecReg 7 V128) (VecReg 13 V128)
        (VecReg 20 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_678 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 674).take 7 = [0x62, 0xb3, 0x95, 0x08, 0x25, 0xfc,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 685. -/
theorem decode_685 :
    decodes_to [0x62, 0x33, 0xdd, 0x00, 0x25, 0xed, 0xd2]
      (VPTERNLOGQ (VecReg 13 V128) (VecReg 20 V128)
        (VecReg 21 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_685 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 681).take 7 = [0x62, 0x33, 0xdd, 0x00, 0x25, 0xed,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 692. -/
theorem decode_692 :
    decodes_to [0x62, 0xc3, 0xd5, 0x00, 0x25, 0xe7, 0xd2]
      (VPTERNLOGQ (VecReg 20 V128) (VecReg 21 V128)
        (VecReg 15 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_692 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 688).take 7 = [0x62, 0xc3, 0xd5, 0x00, 0x25, 0xe7,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 699. -/
theorem decode_699 :
    decodes_to [0x62, 0x83, 0x85, 0x08, 0x25, 0xeb, 0xd2]
      (VPTERNLOGQ (VecReg 21 V128) (VecReg 15 V128)
        (VecReg 27 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_699 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 695).take 7 = [0x62, 0x83, 0x85, 0x08, 0x25, 0xeb,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 706. -/
theorem decode_706 :
    decodes_to [0x62, 0x91, 0xdd, 0x08, 0xef, 0xe2]
      (VPXORQ (VecReg 4 V128) (VecReg 4 V128)
        (VecReg 26 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_706 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 702).take 6 = [0x62, 0x91, 0xdd, 0x08, 0xef, 0xe2] := by
  decide +kernel

/-- The instruction at offset 712. -/
theorem decode_712 :
    decodes_to [0x62, 0x91, 0xd5, 0x08, 0xef, 0xee]
      (VPXORQ (VecReg 5 V128) (VecReg 5 V128)
        (VecReg 30 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_712 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 708).take 6 = [0x62, 0x91, 0xd5, 0x08, 0xef, 0xee] := by
  decide +kernel

/-- The instruction at offset 718. -/
theorem decode_718 :
    decodes_to [0x62, 0x11, 0xa5, 0x08, 0xef, 0xdf]
      (VPXORQ (VecReg 11 V128) (VecReg 11 V128)
        (VecReg 31 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_718 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 714).take 6 = [0x62, 0x11, 0xa5, 0x08, 0xef, 0xdf] := by
  decide +kernel

/-- The instruction at offset 724. -/
theorem decode_724 :
    decodes_to [0x62, 0x81, 0xed, 0x00, 0xef, 0xd4]
      (VPXORQ (VecReg 18 V128) (VecReg 18 V128)
        (VecReg 28 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_724 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 720).take 6 = [0x62, 0x81, 0xed, 0x00, 0xef, 0xd4] := by
  decide +kernel

/-- The instruction at offset 730. -/
theorem decode_730 :
    decodes_to [0x62, 0x01, 0xbd, 0x00, 0xef, 0xc5]
      (VPXORQ (VecReg 24 V128) (VecReg 24 V128)
        (VecReg 29 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_730 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 726).take 6 = [0x62, 0x01, 0xbd, 0x00, 0xef, 0xc5] := by
  decide +kernel

/-- The instruction at offset 736. -/
theorem decode_736 : decodes_to [0x62, 0xf1, 0xdd, 0x08, 0x72, 0xcc, 0x1b]
    (VPROLQ (VecReg 4 V128) (VecReg 4 V128) (Imm8 27)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_736 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 732).take 7 = [0x62, 0xf1, 0xdd, 0x08, 0x72, 0xcc,
      0x1b] := by
  decide +kernel

/-- The instruction at offset 743. -/
theorem decode_743 : decodes_to [0x62, 0xf1, 0xd5, 0x08, 0x72, 0xcd, 0x24]
    (VPROLQ (VecReg 5 V128) (VecReg 5 V128) (Imm8 36)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_743 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 739).take 7 = [0x62, 0xf1, 0xd5, 0x08, 0x72, 0xcd,
      0x24] := by
  decide +kernel

/-- The instruction at offset 750. -/
theorem decode_750 :
    decodes_to [0x62, 0xd1, 0xa5, 0x08, 0x72, 0xcb, 0x0a]
      (VPROLQ (VecReg 11 V128) (VecReg 11 V128)
        (Imm8 10)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_750 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 746).take 7 = [0x62, 0xd1, 0xa5, 0x08, 0x72, 0xcb,
      0x0a] := by
  decide +kernel

/-- The instruction at offset 757. -/
theorem decode_757 :
    decodes_to [0x62, 0xb1, 0xed, 0x00, 0x72, 0xca, 0x0f]
      (VPROLQ (VecReg 18 V128) (VecReg 18 V128)
        (Imm8 15)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_757 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 753).take 7 = [0x62, 0xb1, 0xed, 0x00, 0x72, 0xca,
      0x0f] := by
  decide +kernel

/-- The instruction at offset 764. -/
theorem decode_764 :
    decodes_to [0x62, 0x91, 0xbd, 0x00, 0x72, 0xc8, 0x38]
      (VPROLQ (VecReg 24 V128) (VecReg 24 V128)
        (Imm8 56)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_764 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 760).take 7 = [0x62, 0x91, 0xbd, 0x00, 0x72, 0xc8,
      0x38] := by
  decide +kernel

/-- The instruction at offset 771. -/
theorem decode_771 : decodes_to [0xc5, 0x79, 0x6f, 0xfc]
    (VMOVDQA (VecReg 15 V128) (VecReg 4 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_771 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 767).take 4 = [0xc5, 0x79, 0x6f, 0xfc] := by
  decide +kernel

/-- The instruction at offset 775. -/
theorem decode_775 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xdd]
    (VMOVDQA64 (VecReg 27 V128) (VecReg 5 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_775 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 771).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xdd] := by
  decide +kernel

/-- The instruction at offset 781. -/
theorem decode_781 :
    decodes_to [0x62, 0xd3, 0xd5, 0x08, 0x25, 0xe3, 0xd2]
      (VPTERNLOGQ (VecReg 4 V128) (VecReg 5 V128)
        (VecReg 11 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_781 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 777).take 7 = [0x62, 0xd3, 0xd5, 0x08, 0x25, 0xe3,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 788. -/
theorem decode_788 :
    decodes_to [0x62, 0xb3, 0xa5, 0x08, 0x25, 0xea, 0xd2]
      (VPTERNLOGQ (VecReg 5 V128) (VecReg 11 V128)
        (VecReg 18 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_788 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 784).take 7 = [0x62, 0xb3, 0xa5, 0x08, 0x25, 0xea,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 795. -/
theorem decode_795 :
    decodes_to [0x62, 0x13, 0xed, 0x00, 0x25, 0xd8, 0xd2]
      (VPTERNLOGQ (VecReg 11 V128) (VecReg 18 V128)
        (VecReg 24 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_795 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 791).take 7 = [0x62, 0x13, 0xed, 0x00, 0x25, 0xd8,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 802. -/
theorem decode_802 :
    decodes_to [0x62, 0xc3, 0xbd, 0x00, 0x25, 0xd7, 0xd2]
      (VPTERNLOGQ (VecReg 18 V128) (VecReg 24 V128)
        (VecReg 15 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_802 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 798).take 7 = [0x62, 0xc3, 0xbd, 0x00, 0x25, 0xd7,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 809. -/
theorem decode_809 :
    decodes_to [0x62, 0x03, 0x85, 0x08, 0x25, 0xc3, 0xd2]
      (VPTERNLOGQ (VecReg 24 V128) (VecReg 15 V128)
        (VecReg 27 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_809 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 805).take 7 = [0x62, 0x03, 0x85, 0x08, 0x25, 0xc3,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 816. -/
theorem decode_816 :
    decodes_to [0x62, 0x91, 0xed, 0x08, 0xef, 0xd4]
      (VPXORQ (VecReg 2 V128) (VecReg 2 V128)
        (VecReg 28 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_816 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 812).take 6 = [0x62, 0x91, 0xed, 0x08, 0xef, 0xd4] := by
  decide +kernel

/-- The instruction at offset 822. -/
theorem decode_822 :
    decodes_to [0x62, 0x11, 0xbd, 0x08, 0xef, 0xc5]
      (VPXORQ (VecReg 8 V128) (VecReg 8 V128)
        (VecReg 29 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_822 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 818).take 6 = [0x62, 0x11, 0xbd, 0x08, 0xef, 0xc5] := by
  decide +kernel

/-- The instruction at offset 828. -/
theorem decode_828 :
    decodes_to [0x62, 0x11, 0x8d, 0x08, 0xef, 0xf2]
      (VPXORQ (VecReg 14 V128) (VecReg 14 V128)
        (VecReg 26 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_828 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 824).take 6 = [0x62, 0x11, 0x8d, 0x08, 0xef, 0xf2] := by
  decide +kernel

/-- The instruction at offset 834. -/
theorem decode_834 :
    decodes_to [0x62, 0x81, 0xfd, 0x00, 0xef, 0xc6]
      (VPXORQ (VecReg 16 V128) (VecReg 16 V128)
        (VecReg 30 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_834 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 830).take 6 = [0x62, 0x81, 0xfd, 0x00, 0xef, 0xc6] := by
  decide +kernel

/-- The instruction at offset 840. -/
theorem decode_840 :
    decodes_to [0x62, 0x81, 0xcd, 0x00, 0xef, 0xf7]
      (VPXORQ (VecReg 22 V128) (VecReg 22 V128)
        (VecReg 31 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_840 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 836).take 6 = [0x62, 0x81, 0xcd, 0x00, 0xef, 0xf7] := by
  decide +kernel

/-- The instruction at offset 846. -/
theorem decode_846 : decodes_to [0x62, 0xf1, 0xed, 0x08, 0x72, 0xca, 0x3e]
    (VPROLQ (VecReg 2 V128) (VecReg 2 V128) (Imm8 62)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_846 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 842).take 7 = [0x62, 0xf1, 0xed, 0x08, 0x72, 0xca,
      0x3e] := by
  decide +kernel

/-- The instruction at offset 853. -/
theorem decode_853 : decodes_to [0x62, 0xd1, 0xbd, 0x08, 0x72, 0xc8, 0x37]
    (VPROLQ (VecReg 8 V128) (VecReg 8 V128) (Imm8 55)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_853 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 849).take 7 = [0x62, 0xd1, 0xbd, 0x08, 0x72, 0xc8,
      0x37] := by
  decide +kernel

/-- The instruction at offset 860. -/
theorem decode_860 :
    decodes_to [0x62, 0xd1, 0x8d, 0x08, 0x72, 0xce, 0x27]
      (VPROLQ (VecReg 14 V128) (VecReg 14 V128)
        (Imm8 39)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_860 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 856).take 7 = [0x62, 0xd1, 0x8d, 0x08, 0x72, 0xce,
      0x27] := by
  decide +kernel

/-- The instruction at offset 867. -/
theorem decode_867 :
    decodes_to [0x62, 0xb1, 0xfd, 0x00, 0x72, 0xc8, 0x29]
      (VPROLQ (VecReg 16 V128) (VecReg 16 V128)
        (Imm8 41)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_867 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 863).take 7 = [0x62, 0xb1, 0xfd, 0x00, 0x72, 0xc8,
      0x29] := by
  decide +kernel

/-- The instruction at offset 874. -/
theorem decode_874 : decodes_to [0x62, 0xb1, 0xcd, 0x00, 0x72, 0xce, 0x02]
    (VPROLQ (VecReg 22 V128) (VecReg 22 V128) (Imm8 2)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_874 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 870).take 7 = [0x62, 0xb1, 0xcd, 0x00, 0x72, 0xce,
      0x02] := by
  decide +kernel

/-- The instruction at offset 881. -/
theorem decode_881 : decodes_to [0xc5, 0x79, 0x6f, 0xfa]
    (VMOVDQA (VecReg 15 V128) (VecReg 2 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_881 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 877).take 4 = [0xc5, 0x79, 0x6f, 0xfa] := by
  decide +kernel

/-- The instruction at offset 885. -/
theorem decode_885 : decodes_to [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xd8]
    (VMOVDQA64 (VecReg 27 V128) (VecReg 8 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_885 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 881).take 6 = [0x62, 0x41, 0xfd, 0x08, 0x6f, 0xd8] := by
  decide +kernel

/-- The instruction at offset 891. -/
theorem decode_891 :
    decodes_to [0x62, 0xd3, 0xbd, 0x08, 0x25, 0xd6, 0xd2]
      (VPTERNLOGQ (VecReg 2 V128) (VecReg 8 V128)
        (VecReg 14 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_891 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 887).take 7 = [0x62, 0xd3, 0xbd, 0x08, 0x25, 0xd6,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 898. -/
theorem decode_898 :
    decodes_to [0x62, 0x33, 0x8d, 0x08, 0x25, 0xc0, 0xd2]
      (VPTERNLOGQ (VecReg 8 V128) (VecReg 14 V128)
        (VecReg 16 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_898 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 894).take 7 = [0x62, 0x33, 0x8d, 0x08, 0x25, 0xc0,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 905. -/
theorem decode_905 :
    decodes_to [0x62, 0x33, 0xfd, 0x00, 0x25, 0xf6, 0xd2]
      (VPTERNLOGQ (VecReg 14 V128) (VecReg 16 V128)
        (VecReg 22 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_905 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 901).take 7 = [0x62, 0x33, 0xfd, 0x00, 0x25, 0xf6,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 912. -/
theorem decode_912 :
    decodes_to [0x62, 0xc3, 0xcd, 0x00, 0x25, 0xc7, 0xd2]
      (VPTERNLOGQ (VecReg 16 V128) (VecReg 22 V128)
        (VecReg 15 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_912 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 908).take 7 = [0x62, 0xc3, 0xcd, 0x00, 0x25, 0xc7,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 919. -/
theorem decode_919 :
    decodes_to [0x62, 0x83, 0x85, 0x08, 0x25, 0xf3, 0xd2]
      (VPTERNLOGQ (VecReg 22 V128) (VecReg 15 V128)
        (VecReg 27 V128) (Imm8 210)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_919 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 915).take 7 = [0x62, 0x83, 0x85, 0x08, 0x25, 0xf3,
      0xd2] := by
  decide +kernel

/-- The instruction at offset 926. -/
theorem decode_926 :
    decodes_to [0xc5, 0x7a, 0x7e, 0x3e]
      (VMOVQ (VecReg 15 V128)
        (InMem M64 (Ea 6 none 0))) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_926 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 922).take 4 = [0xc5, 0x7a, 0x7e, 0x3e] := by
  decide +kernel

/-- The instruction at offset 930. -/
theorem decode_930 :
    decodes_to [0xc5, 0x81, 0xef, 0xc0]
      (VPXOR (VecReg 0 V128) (VecReg 15 V128)
        (VecReg 0 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_930 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 926).take 4 = [0xc5, 0x81, 0xef, 0xc0] := by
  decide +kernel

/-- The instruction at offset 934. -/
theorem decode_934 : decodes_to [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xf9]
    (VMOVDQA64 (VecReg 31 V128) (VecReg 1 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_934 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 930).take 6 = [0x62, 0x61, 0xfd, 0x08, 0x6f, 0xf9] := by
  decide +kernel

/-- The instruction at offset 940. -/
theorem decode_940 : decodes_to [0xc5, 0xf9, 0x6f, 0xce]
    (VMOVDQA (VecReg 1 V128) (VecReg 6 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_940 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 936).take 4 = [0xc5, 0xf9, 0x6f, 0xce] := by
  decide +kernel

/-- The instruction at offset 944. -/
theorem decode_944 : decodes_to [0xc5, 0x79, 0x7f, 0xce]
    (VMOVDQA (VecReg 6 V128) (VecReg 9 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_944 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 940).take 4 = [0xc5, 0x79, 0x7f, 0xce] := by
  decide +kernel

/-- The instruction at offset 948. -/
theorem decode_948 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xcf]
    (VMOVDQA64 (VecReg 9 V128) (VecReg 23 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_948 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 944).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xcf] := by
  decide +kernel

/-- The instruction at offset 954. -/
theorem decode_954 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xfe]
    (VMOVDQA64 (VecReg 23 V128) (VecReg 14 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_954 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 950).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xfe] := by
  decide +kernel

/-- The instruction at offset 960. -/
theorem decode_960 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xf5]
    (VMOVDQA64 (VecReg 14 V128) (VecReg 21 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_960 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 956).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xf5] := by
  decide +kernel

/-- The instruction at offset 966. -/
theorem decode_966 : decodes_to [0x62, 0xe1, 0xfd, 0x08, 0x6f, 0xea]
    (VMOVDQA64 (VecReg 21 V128) (VecReg 2 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_966 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 962).take 6 = [0x62, 0xe1, 0xfd, 0x08, 0x6f, 0xea] := by
  decide +kernel

/-- The instruction at offset 972. -/
theorem decode_972 : decodes_to [0xc5, 0x79, 0x7f, 0xe2]
    (VMOVDQA (VecReg 2 V128) (VecReg 12 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_972 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 968).take 4 = [0xc5, 0x79, 0x7f, 0xe2] := by
  decide +kernel

/-- The instruction at offset 976. -/
theorem decode_976 : decodes_to [0xc4, 0x41, 0x79, 0x6f, 0xe5]
    (VMOVDQA (VecReg 12 V128) (VecReg 13 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_976 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 972).take 5 = [0xc4, 0x41, 0x79, 0x6f, 0xe5] := by
  decide +kernel

/-- The instruction at offset 981. -/
theorem decode_981 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xec]
    (VMOVDQA64 (VecReg 13 V128) (VecReg 20 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_981 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 977).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xec] := by
  decide +kernel

/-- The instruction at offset 987. -/
theorem decode_987 : decodes_to [0x62, 0x81, 0xfd, 0x08, 0x6f, 0xe0]
    (VMOVDQA64 (VecReg 20 V128) (VecReg 24 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_987 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 983).take 6 = [0x62, 0x81, 0xfd, 0x08, 0x6f, 0xe0] := by
  decide +kernel

/-- The instruction at offset 993. -/
theorem decode_993 : decodes_to [0x62, 0x21, 0xfd, 0x08, 0x6f, 0xc0]
    (VMOVDQA64 (VecReg 24 V128) (VecReg 16 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_993 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 989).take 6 = [0x62, 0x21, 0xfd, 0x08, 0x6f, 0xc0] := by
  decide +kernel

/-- The instruction at offset 999. -/
theorem decode_999 : decodes_to [0x62, 0xe1, 0xfd, 0x08, 0x6f, 0xc4]
    (VMOVDQA64 (VecReg 16 V128) (VecReg 4 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_999 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 995).take 6 = [0x62, 0xe1, 0xfd, 0x08, 0x6f, 0xc4] := by
  decide +kernel

/-- The instruction at offset 1005. -/
theorem decode_1005 : decodes_to [0x62, 0x91, 0xfd, 0x08, 0x6f, 0xe1]
    (VMOVDQA64 (VecReg 4 V128) (VecReg 25 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1005 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1001).take 6 = [0x62, 0x91, 0xfd, 0x08, 0x6f, 0xe1] := by
  decide +kernel

/-- The instruction at offset 1011. -/
theorem decode_1011 : decodes_to [0x62, 0x21, 0xfd, 0x08, 0x6f, 0xce]
    (VMOVDQA64 (VecReg 25 V128) (VecReg 22 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1011 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1007).take 6 = [0x62, 0x21, 0xfd, 0x08, 0x6f, 0xce] := by
  decide +kernel

/-- The instruction at offset 1017. -/
theorem decode_1017 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xf0]
    (VMOVDQA64 (VecReg 22 V128) (VecReg 8 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1017 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1013).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xf0] := by
  decide +kernel

/-- The instruction at offset 1023. -/
theorem decode_1023 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xc1]
    (VMOVDQA64 (VecReg 8 V128) (VecReg 17 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1023 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1019).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xc1] := by
  decide +kernel

/-- The instruction at offset 1029. -/
theorem decode_1029 : decodes_to [0x62, 0xe1, 0xfd, 0x08, 0x6f, 0xcd]
    (VMOVDQA64 (VecReg 17 V128) (VecReg 5 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1029 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1025).take 6 = [0x62, 0xe1, 0xfd, 0x08, 0x6f, 0xcd] := by
  decide +kernel

/-- The instruction at offset 1035. -/
theorem decode_1035 : decodes_to [0xc5, 0xf9, 0x6f, 0xeb]
    (VMOVDQA (VecReg 5 V128) (VecReg 3 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1035 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1031).take 4 = [0xc5, 0xf9, 0x6f, 0xeb] := by
  decide +kernel

/-- The instruction at offset 1039. -/
theorem decode_1039 : decodes_to [0x62, 0xb1, 0xfd, 0x08, 0x6f, 0xdb]
    (VMOVDQA64 (VecReg 3 V128) (VecReg 19 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1039 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1035).take 6 = [0x62, 0xb1, 0xfd, 0x08, 0x6f, 0xdb] := by
  decide +kernel

/-- The instruction at offset 1045. -/
theorem decode_1045 : decodes_to [0x62, 0xa1, 0xfd, 0x08, 0x6f, 0xda]
    (VMOVDQA64 (VecReg 19 V128) (VecReg 18 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1045 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1041).take 6 = [0x62, 0xa1, 0xfd, 0x08, 0x6f, 0xda] := by
  decide +kernel

/-- The instruction at offset 1051. -/
theorem decode_1051 : decodes_to [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xd3]
    (VMOVDQA64 (VecReg 18 V128) (VecReg 11 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1051 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1047).take 6 = [0x62, 0xc1, 0xfd, 0x08, 0x6f, 0xd3] := by
  decide +kernel

/-- The instruction at offset 1057. -/
theorem decode_1057 : decodes_to [0xc5, 0x79, 0x6f, 0xdf]
    (VMOVDQA (VecReg 11 V128) (VecReg 7 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1057 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1053).take 4 = [0xc5, 0x79, 0x6f, 0xdf] := by
  decide +kernel

/-- The instruction at offset 1061. -/
theorem decode_1061 : decodes_to [0xc5, 0x79, 0x7f, 0xd7]
    (VMOVDQA (VecReg 7 V128) (VecReg 10 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1061 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1057).take 4 = [0xc5, 0x79, 0x7f, 0xd7] := by
  decide +kernel

/-- The instruction at offset 1065. -/
theorem decode_1065 : decodes_to [0x62, 0x11, 0xfd, 0x08, 0x6f, 0xd7]
    (VMOVDQA64 (VecReg 10 V128) (VecReg 31 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1065 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1061).take 6 = [0x62, 0x11, 0xfd, 0x08, 0x6f, 0xd7] := by
  decide +kernel

/-- The instruction at offset 1071. -/
theorem decode_1071 : decodes_to [0x48, 0x83, 0xc6, 0x08]
    (ADD (GenReg 6 G64) (Imm8 8)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1071 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1067).take 4 = [0x48, 0x83, 0xc6, 0x08] := by
  decide +kernel

/-- The instruction at offset 1075. -/
theorem decode_1075 : decodes_to [0x83, 0xe8, 0x01] (SUB (GenReg 0 G32) (Imm8 1)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1075 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1071).take 3 = [0x83, 0xe8, 0x01] := by
  decide +kernel

/-- The instruction at offset 1078. -/
theorem decode_1078 : decodes_to [0x0f, 0x85, 0xa0, 0xfc, 0xff, 0xff]
    (JCC .IfNotZero (Imm32 0xfffffca0)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1078 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1074).take 6 = [0x0f, 0x85, 0xa0, 0xfc, 0xff, 0xff] := by
  decide +kernel

/-- The instruction at offset 1084. -/
theorem decode_1084 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x07]
      (VMOVQ (InMem M64 (Ea 7 none 0))
        (VecReg 0 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1084 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1080).take 4 = [0xc5, 0xf9, 0xd6, 0x07] := by
  decide +kernel

/-- The instruction at offset 1088. -/
theorem decode_1088 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x4f, 0x08]
      (VMOVQ (InMem M64 (Ea 7 none 8))
        (VecReg 1 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1088 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1084).take 5 = [0xc5, 0xf9, 0xd6, 0x4f, 0x08] := by
  decide +kernel

/-- The instruction at offset 1093. -/
theorem decode_1093 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x57, 0x10]
      (VMOVQ (InMem M64 (Ea 7 none 16))
        (VecReg 2 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1093 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1089).take 5 = [0xc5, 0xf9, 0xd6, 0x57, 0x10] := by
  decide +kernel

/-- The instruction at offset 1098. -/
theorem decode_1098 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x5f, 0x18]
      (VMOVQ (InMem M64 (Ea 7 none 24))
        (VecReg 3 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1098 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1094).take 5 = [0xc5, 0xf9, 0xd6, 0x5f, 0x18] := by
  decide +kernel

/-- The instruction at offset 1103. -/
theorem decode_1103 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x67, 0x20]
      (VMOVQ (InMem M64 (Ea 7 none 32))
        (VecReg 4 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1103 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1099).take 5 = [0xc5, 0xf9, 0xd6, 0x67, 0x20] := by
  decide +kernel

/-- The instruction at offset 1108. -/
theorem decode_1108 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x6f, 0x28]
      (VMOVQ (InMem M64 (Ea 7 none 40))
        (VecReg 5 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1108 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1104).take 5 = [0xc5, 0xf9, 0xd6, 0x6f, 0x28] := by
  decide +kernel

/-- The instruction at offset 1113. -/
theorem decode_1113 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x77, 0x30]
      (VMOVQ (InMem M64 (Ea 7 none 48))
        (VecReg 6 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1113 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1109).take 5 = [0xc5, 0xf9, 0xd6, 0x77, 0x30] := by
  decide +kernel

/-- The instruction at offset 1118. -/
theorem decode_1118 :
    decodes_to [0xc5, 0xf9, 0xd6, 0x7f, 0x38]
      (VMOVQ (InMem M64 (Ea 7 none 56))
        (VecReg 7 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1118 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1114).take 5 = [0xc5, 0xf9, 0xd6, 0x7f, 0x38] := by
  decide +kernel

/-- The instruction at offset 1123. -/
theorem decode_1123 :
    decodes_to [0xc5, 0x79, 0xd6, 0x47, 0x40]
      (VMOVQ (InMem M64 (Ea 7 none 64))
        (VecReg 8 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1123 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1119).take 5 = [0xc5, 0x79, 0xd6, 0x47, 0x40] := by
  decide +kernel

/-- The instruction at offset 1128. -/
theorem decode_1128 :
    decodes_to [0xc5, 0x79, 0xd6, 0x4f, 0x48]
      (VMOVQ (InMem M64 (Ea 7 none 72))
        (VecReg 9 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1128 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1124).take 5 = [0xc5, 0x79, 0xd6, 0x4f, 0x48] := by
  decide +kernel

/-- The instruction at offset 1133. -/
theorem decode_1133 :
    decodes_to [0xc5, 0x79, 0xd6, 0x57, 0x50]
      (VMOVQ (InMem M64 (Ea 7 none 80))
        (VecReg 10 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1133 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1129).take 5 = [0xc5, 0x79, 0xd6, 0x57, 0x50] := by
  decide +kernel

/-- The instruction at offset 1138. -/
theorem decode_1138 :
    decodes_to [0xc5, 0x79, 0xd6, 0x5f, 0x58]
      (VMOVQ (InMem M64 (Ea 7 none 88))
        (VecReg 11 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1138 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1134).take 5 = [0xc5, 0x79, 0xd6, 0x5f, 0x58] := by
  decide +kernel

/-- The instruction at offset 1143. -/
theorem decode_1143 :
    decodes_to [0xc5, 0x79, 0xd6, 0x67, 0x60]
      (VMOVQ (InMem M64 (Ea 7 none 96))
        (VecReg 12 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1143 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1139).take 5 = [0xc5, 0x79, 0xd6, 0x67, 0x60] := by
  decide +kernel

/-- The instruction at offset 1148. -/
theorem decode_1148 :
    decodes_to [0xc5, 0x79, 0xd6, 0x6f, 0x68]
      (VMOVQ (InMem M64 (Ea 7 none 104))
        (VecReg 13 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1148 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1144).take 5 = [0xc5, 0x79, 0xd6, 0x6f, 0x68] := by
  decide +kernel

/-- The instruction at offset 1153. -/
theorem decode_1153 :
    decodes_to [0xc5, 0x79, 0xd6, 0x77, 0x70]
      (VMOVQ (InMem M64 (Ea 7 none 112))
        (VecReg 14 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1153 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1149).take 5 = [0xc5, 0x79, 0xd6, 0x77, 0x70] := by
  decide +kernel

/-- The instruction at offset 1158. -/
theorem decode_1158 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xf8]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 16 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1158 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1154).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xf8] := by
  decide +kernel

/-- The instruction at offset 1164. -/
theorem decode_1164 :
    decodes_to [0xc5, 0x79, 0xd6, 0x7f, 0x78]
      (VMOVQ (InMem M64 (Ea 7 none 120))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1164 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1160).take 5 = [0xc5, 0x79, 0xd6, 0x7f, 0x78] := by
  decide +kernel

/-- The instruction at offset 1169. -/
theorem decode_1169 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xf9]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 17 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1169 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1165).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xf9] := by
  decide +kernel

/-- The instruction at offset 1175. -/
theorem decode_1175 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0x80, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 128))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1175 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1171).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0x80, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1183. -/
theorem decode_1183 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfa]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 18 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1183 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1179).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfa] := by
  decide +kernel

/-- The instruction at offset 1189. -/
theorem decode_1189 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0x88, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 136))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1189 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1185).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0x88, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1197. -/
theorem decode_1197 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfb]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 19 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1197 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1193).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfb] := by
  decide +kernel

/-- The instruction at offset 1203. -/
theorem decode_1203 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0x90, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 144))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1203 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1199).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0x90, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1211. -/
theorem decode_1211 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfc]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 20 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1211 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1207).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfc] := by
  decide +kernel

/-- The instruction at offset 1217. -/
theorem decode_1217 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0x98, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 152))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1217 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1213).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0x98, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1225. -/
theorem decode_1225 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfd]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 21 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1225 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1221).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfd] := by
  decide +kernel

/-- The instruction at offset 1231. -/
theorem decode_1231 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0xa0, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 160))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1231 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1227).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0xa0, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1239. -/
theorem decode_1239 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfe]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 22 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1239 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1235).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xfe] := by
  decide +kernel

/-- The instruction at offset 1245. -/
theorem decode_1245 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0xa8, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 168))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1245 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1241).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0xa8, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1253. -/
theorem decode_1253 : decodes_to [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xff]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 23 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1253 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1249).take 6 = [0x62, 0x31, 0xfd, 0x08, 0x6f, 0xff] := by
  decide +kernel

/-- The instruction at offset 1259. -/
theorem decode_1259 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0xb0, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 176))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1259 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1255).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0xb0, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1267. -/
theorem decode_1267 : decodes_to [0x62, 0x11, 0xfd, 0x08, 0x6f, 0xf8]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 24 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1267 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1263).take 6 = [0x62, 0x11, 0xfd, 0x08, 0x6f, 0xf8] := by
  decide +kernel

/-- The instruction at offset 1273. -/
theorem decode_1273 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0xb8, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 184))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1273 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1269).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0xb8, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1281. -/
theorem decode_1281 : decodes_to [0x62, 0x11, 0xfd, 0x08, 0x6f, 0xf9]
    (VMOVDQA64 (VecReg 15 V128) (VecReg 25 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1281 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1277).take 6 = [0x62, 0x11, 0xfd, 0x08, 0x6f, 0xf9] := by
  decide +kernel

/-- The instruction at offset 1287. -/
theorem decode_1287 :
    decodes_to [0xc5, 0x79, 0xd6, 0xbf, 0xc0, 0x00, 0x00, 0x00]
      (VMOVQ (InMem M64 (Ea 7 none 192))
        (VecReg 15 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1287 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1283).take 8 = [0xc5, 0x79, 0xd6, 0xbf, 0xc0, 0x00, 0x00,
      0x00] := by
  decide +kernel

/-- The instruction at offset 1295. -/
theorem decode_1295 :
    decodes_to [0x62, 0xa1, 0xfd, 0x00, 0xef, 0xc0]
      (VPXORQ (VecReg 16 V128) (VecReg 16 V128)
        (VecReg 16 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1295 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1291).take 6 = [0x62, 0xa1, 0xfd, 0x00, 0xef, 0xc0] := by
  decide +kernel

/-- The instruction at offset 1301. -/
theorem decode_1301 :
    decodes_to [0x62, 0xa1, 0xf5, 0x00, 0xef, 0xc9]
      (VPXORQ (VecReg 17 V128) (VecReg 17 V128)
        (VecReg 17 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1301 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1297).take 6 = [0x62, 0xa1, 0xf5, 0x00, 0xef, 0xc9] := by
  decide +kernel

/-- The instruction at offset 1307. -/
theorem decode_1307 :
    decodes_to [0x62, 0xa1, 0xed, 0x00, 0xef, 0xd2]
      (VPXORQ (VecReg 18 V128) (VecReg 18 V128)
        (VecReg 18 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1307 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1303).take 6 = [0x62, 0xa1, 0xed, 0x00, 0xef, 0xd2] := by
  decide +kernel

/-- The instruction at offset 1313. -/
theorem decode_1313 :
    decodes_to [0x62, 0xa1, 0xe5, 0x00, 0xef, 0xdb]
      (VPXORQ (VecReg 19 V128) (VecReg 19 V128)
        (VecReg 19 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1313 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1309).take 6 = [0x62, 0xa1, 0xe5, 0x00, 0xef, 0xdb] := by
  decide +kernel

/-- The instruction at offset 1319. -/
theorem decode_1319 :
    decodes_to [0x62, 0xa1, 0xdd, 0x00, 0xef, 0xe4]
      (VPXORQ (VecReg 20 V128) (VecReg 20 V128)
        (VecReg 20 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1319 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1315).take 6 = [0x62, 0xa1, 0xdd, 0x00, 0xef, 0xe4] := by
  decide +kernel

/-- The instruction at offset 1325. -/
theorem decode_1325 :
    decodes_to [0x62, 0xa1, 0xd5, 0x00, 0xef, 0xed]
      (VPXORQ (VecReg 21 V128) (VecReg 21 V128)
        (VecReg 21 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1325 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1321).take 6 = [0x62, 0xa1, 0xd5, 0x00, 0xef, 0xed] := by
  decide +kernel

/-- The instruction at offset 1331. -/
theorem decode_1331 :
    decodes_to [0x62, 0xa1, 0xcd, 0x00, 0xef, 0xf6]
      (VPXORQ (VecReg 22 V128) (VecReg 22 V128)
        (VecReg 22 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1331 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1327).take 6 = [0x62, 0xa1, 0xcd, 0x00, 0xef, 0xf6] := by
  decide +kernel

/-- The instruction at offset 1337. -/
theorem decode_1337 :
    decodes_to [0x62, 0xa1, 0xc5, 0x00, 0xef, 0xff]
      (VPXORQ (VecReg 23 V128) (VecReg 23 V128)
        (VecReg 23 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1337 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1333).take 6 = [0x62, 0xa1, 0xc5, 0x00, 0xef, 0xff] := by
  decide +kernel

/-- The instruction at offset 1343. -/
theorem decode_1343 :
    decodes_to [0x62, 0x01, 0xbd, 0x00, 0xef, 0xc0]
      (VPXORQ (VecReg 24 V128) (VecReg 24 V128)
        (VecReg 24 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1343 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1339).take 6 = [0x62, 0x01, 0xbd, 0x00, 0xef, 0xc0] := by
  decide +kernel

/-- The instruction at offset 1349. -/
theorem decode_1349 :
    decodes_to [0x62, 0x01, 0xb5, 0x00, 0xef, 0xc9]
      (VPXORQ (VecReg 25 V128) (VecReg 25 V128)
        (VecReg 25 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1349 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1345).take 6 = [0x62, 0x01, 0xb5, 0x00, 0xef, 0xc9] := by
  decide +kernel

/-- The instruction at offset 1355. -/
theorem decode_1355 :
    decodes_to [0x62, 0x01, 0xad, 0x00, 0xef, 0xd2]
      (VPXORQ (VecReg 26 V128) (VecReg 26 V128)
        (VecReg 26 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1355 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1351).take 6 = [0x62, 0x01, 0xad, 0x00, 0xef, 0xd2] := by
  decide +kernel

/-- The instruction at offset 1361. -/
theorem decode_1361 :
    decodes_to [0x62, 0x01, 0xa5, 0x00, 0xef, 0xdb]
      (VPXORQ (VecReg 27 V128) (VecReg 27 V128)
        (VecReg 27 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1361 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1357).take 6 = [0x62, 0x01, 0xa5, 0x00, 0xef, 0xdb] := by
  decide +kernel

/-- The instruction at offset 1367. -/
theorem decode_1367 :
    decodes_to [0x62, 0x01, 0x9d, 0x00, 0xef, 0xe4]
      (VPXORQ (VecReg 28 V128) (VecReg 28 V128)
        (VecReg 28 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1367 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1363).take 6 = [0x62, 0x01, 0x9d, 0x00, 0xef, 0xe4] := by
  decide +kernel

/-- The instruction at offset 1373. -/
theorem decode_1373 :
    decodes_to [0x62, 0x01, 0x95, 0x00, 0xef, 0xed]
      (VPXORQ (VecReg 29 V128) (VecReg 29 V128)
        (VecReg 29 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1373 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1369).take 6 = [0x62, 0x01, 0x95, 0x00, 0xef, 0xed] := by
  decide +kernel

/-- The instruction at offset 1379. -/
theorem decode_1379 :
    decodes_to [0x62, 0x01, 0x8d, 0x00, 0xef, 0xf6]
      (VPXORQ (VecReg 30 V128) (VecReg 30 V128)
        (VecReg 30 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1379 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1375).take 6 = [0x62, 0x01, 0x8d, 0x00, 0xef, 0xf6] := by
  decide +kernel

/-- The instruction at offset 1385. -/
theorem decode_1385 :
    decodes_to [0x62, 0x01, 0x85, 0x00, 0xef, 0xff]
      (VPXORQ (VecReg 31 V128) (VecReg 31 V128)
        (VecReg 31 V128)) :=
  decodes_to_of_decode (by decide +kernel)

theorem after_pad_1385 :
    (sha3_keccak_f1600_x1_avx512_tmc.drop 1381).take 6 = [0x62, 0x01, 0x85, 0x00, 0xef, 0xff] := by
  decide +kernel

end sha3_keccak_f1600_x1_avx512

end FrodoAsm.X86
