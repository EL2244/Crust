import Proof.Model.Small

/-! # The x86-64 instructions of the routines and their operands -/

namespace FrodoAsm.X86

/-- The width at which an instruction uses a general register. -/
inductive gpr_width where
  | G64 | G32
  deriving DecidableEq

/-- The width at which an instruction uses a vector register. -/
inductive vec_width where
  | V512 | V256 | V128
  deriving DecidableEq

/-- The width of an operand in memory. -/
inductive mem_width where
  | M512 | M256 | M128 | M64 | M32 | M16
  deriving DecidableEq

export gpr_width (G64 G32)
export vec_width (V512 V256 V128)
export mem_width (M512 M256 M128 M64 M32 M16)

/-- The bits of an operand in memory. -/
def mem_bits : mem_width → Nat
  | M512 => 512
  | M256 => 256
  | M128 => 128
  | M64 => 64
  | M32 => 32
  | M16 => 16

/-- The width in memory that goes with a general register. -/
def gpr_mem_width : gpr_width → mem_width
  | G64 => M64
  | G32 => M32

/-- The width in memory that goes with a vector register. -/
def vec_mem_width : vec_width → mem_width
  | V512 => M512
  | V256 => M256
  | V128 => M128

/-- An address: a base register, perhaps an index register with the logarithm of its scale, and a
displacement. -/
inductive address_form where
  | Ea (base : BitVec 4) (index : Option (BitVec 4 × BitVec 2)) (disp : BitVec 64)
  deriving DecidableEq

export address_form (Ea)

/-- An operand: a register, a constant, or memory. -/
inductive operand where
  | GenReg (r : BitVec 4) (w : gpr_width)
  | VecReg (r : BitVec 5) (w : vec_width)
  | Imm8 (i : BitVec 8)
  | Imm32 (i : BitVec 32)
  | Imm64 (i : BitVec 64)
  | InMem (w : mem_width) (a : address_form)
  deriving DecidableEq

export operand (GenReg VecReg Imm8 Imm32 Imm64 InMem)

/-- The condition of a jump, on the zero flag. -/
inductive condition where
  | IfZero | IfNotZero
  deriving DecidableEq

export condition (IfZero IfNotZero)

/-- The instructions, each with its operands in the order of the vendor's manual. -/
inductive instruction where
  | ADD (dest src : operand)
  | AND (dest src : operand)
  | ANDN (dest src1 src2 : operand)
  | CMP (src1 src2 : operand)
  | ENDBR64
  | IMUL (dest src : operand)
  | JCC (c : condition) (displacement : operand)
  | LEA (dest : operand) (a : address_form)
  | MOV (dest src : operand)
  | RET
  | RORX (dest src imm : operand)
  | SAR (dest count : operand)
  | SHL (dest count : operand)
  | SHR (dest count : operand)
  | SUB (dest src : operand)
  | VAESENC (dest src1 src2 : operand)
  | VAESENCLAST (dest src1 src2 : operand)
  | VBROADCASTI128 (dest src : operand)
  | VBROADCASTI32X4 (dest src : operand)
  | VEXTRACTI128 (dest src imm : operand)
  | VEXTRACTI32X4 (dest src imm : operand)
  | VINSERTI128 (dest src1 src2 imm : operand)
  | VMOVD (dest src : operand)
  | VMOVDQA (dest src : operand)
  | VMOVDQA64 (dest src : operand)
  | VMOVDQU (dest src : operand)
  | VMOVDQU64 (dest src : operand)
  | VMOVQ (dest src : operand)
  | VPADDW (dest src1 src2 : operand)
  | VPANDN (dest src1 src2 : operand)
  | VPBLENDD (dest src1 src2 imm : operand)
  | VPBROADCASTD (dest src : operand)
  | VPBROADCASTQ (dest src : operand)
  | VPBROADCASTW (dest src : operand)
  | VPCMPGTW (dest src1 src2 : operand)
  | VPDPWSSD (dest src1 src2 : operand)
  | VPERM2I128 (dest src1 src2 imm : operand)
  | VPERMI2W (dest src1 src2 : operand)
  | VPINSRQ (dest src1 src2 imm : operand)
  | VPMOVDW (dest src : operand)
  | VPMULLW (dest src1 src2 : operand)
  | VPOR (dest src1 src2 : operand)
  | VPROLQ (dest src imm : operand)
  | VPROLVQ (dest src1 src2 : operand)
  | VPSHUFB (dest src1 src2 : operand)
  | VPSHUFD (dest src imm : operand)
  | VPSLLD (dest src imm : operand)
  | VPSLLQ (dest src imm : operand)
  | VPSLLVQ (dest src1 src2 : operand)
  | VPSLLW (dest src imm : operand)
  | VPSRAW (dest src imm : operand)
  | VPSRLD (dest src imm : operand)
  | VPSRLQ (dest src imm : operand)
  | VPSRLVQ (dest src1 src2 : operand)
  | VPSRLW (dest src imm : operand)
  | VPSUBW (dest src1 src2 : operand)
  | VPTERNLOGQ (dest src1 src2 imm : operand)
  | VPUNPCKHDQ (dest src1 src2 : operand)
  | VPUNPCKHQDQ (dest src1 src2 : operand)
  | VPUNPCKHWD (dest src1 src2 : operand)
  | VPUNPCKLDQ (dest src1 src2 : operand)
  | VPUNPCKLQDQ (dest src1 src2 : operand)
  | VPUNPCKLWD (dest src1 src2 : operand)
  | VPXOR (dest src1 src2 : operand)
  | VPXORQ (dest src1 src2 : operand)
  | VSHUFI64X2 (dest src1 src2 imm : operand)
  | VZEROUPPER
  | XOR (dest src : operand)
  deriving DecidableEq

export instruction (
  ADD AND ANDN CMP ENDBR64 IMUL JCC LEA MOV RET RORX SAR SHL SHR SUB VAESENC VAESENCLAST
  VBROADCASTI128 VBROADCASTI32X4 VEXTRACTI128 VEXTRACTI32X4 VINSERTI128 VMOVD VMOVDQA VMOVDQA64
  VMOVDQU VMOVDQU64 VMOVQ VPADDW VPANDN VPBLENDD VPBROADCASTD VPBROADCASTQ VPBROADCASTW VPCMPGTW
  VPDPWSSD VPERM2I128 VPERMI2W VPINSRQ VPMOVDW VPMULLW VPOR VPROLQ VPROLVQ VPSHUFB VPSHUFD
  VPSLLD VPSLLQ VPSLLVQ VPSLLW VPSRAW VPSRLD VPSRLQ VPSRLVQ VPSRLW VPSUBW VPTERNLOGQ VPUNPCKHDQ
  VPUNPCKHQDQ VPUNPCKHWD VPUNPCKLDQ VPUNPCKLQDQ VPUNPCKLWD VPXOR VPXORQ VSHUFI64X2 VZEROUPPER
  XOR)

end FrodoAsm.X86
