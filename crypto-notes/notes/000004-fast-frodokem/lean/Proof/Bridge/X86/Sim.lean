import Proof.Bridge.X86.Arith
import Proof.Bridge.X86.Moves
import Proof.Bridge.X86.Permute
import Proof.Bridge.X86.Scalar

/-! # Each instruction of the working model steps as its translation does -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core FrodoAsm.X86

theorem sim {j : instruction} {i : Instr} (h : tr j = some i) (c : admitted j = true) : Sim j i := by
  cases j
  case ADD => exact sim_ADD h c
  case AND => exact sim_AND h c
  case ANDN => exact sim_ANDN h c
  case CMP => exact sim_CMP h c
  case ENDBR64 => exact sim_ENDBR64 h
  case IMUL => exact sim_IMUL h c
  case JCC => exact sim_JCC h
  case LEA => exact sim_LEA h c
  case MOV => exact sim_MOV h c
  case RET => exact sim_RET h
  case RORX => exact sim_RORX h c
  case SAR => exact sim_SAR h c
  case SHL => exact sim_SHL h c
  case SHR => exact sim_SHR h c
  case SUB => exact sim_SUB h c
  case VAESENC => exact sim_VAESENC h c
  case VAESENCLAST => exact sim_VAESENCLAST h c
  case VBROADCASTI128 => exact sim_VBROADCASTI128 h c
  case VBROADCASTI32X4 => exact sim_VBROADCASTI32X4 h c
  case VEXTRACTI128 => exact sim_VEXTRACTI128 h c
  case VEXTRACTI32X4 => exact sim_VEXTRACTI32X4 h c
  case VINSERTI128 => exact sim_VINSERTI128 h c
  case VMOVD => exact sim_VMOVD h c
  case VMOVDQA => exact sim_VMOVDQA h c
  case VMOVDQA64 => exact sim_VMOVDQA64 h c
  case VMOVDQU => exact sim_VMOVDQU h c
  case VMOVDQU64 => exact sim_VMOVDQU64 h c
  case VMOVQ => exact sim_VMOVQ h c
  case VPADDW => exact sim_VPADDW h c
  case VPANDN => exact sim_VPANDN h c
  case VPBLENDD => exact sim_VPBLENDD h c
  case VPBROADCASTD => exact sim_VPBROADCASTD h c
  case VPBROADCASTQ => exact sim_VPBROADCASTQ h c
  case VPBROADCASTW => exact sim_VPBROADCASTW h c
  case VPCMPGTW => exact sim_VPCMPGTW h c
  case VPDPWSSD => exact sim_VPDPWSSD h c
  case VPERM2I128 => exact sim_VPERM2I128 h c
  case VPERMI2W => exact sim_VPERMI2W h c
  case VPINSRQ => exact sim_VPINSRQ h c
  case VPMOVDW => exact sim_VPMOVDW h c
  case VPMULLW => exact sim_VPMULLW h c
  case VPOR => exact sim_VPOR h c
  case VPROLQ => exact sim_VPROLQ h c
  case VPROLVQ => exact sim_VPROLVQ h c
  case VPSHUFB => exact sim_VPSHUFB h c
  case VPSHUFD => exact sim_VPSHUFD h c
  case VPSLLD => exact sim_VPSLLD h c
  case VPSLLQ => exact sim_VPSLLQ h c
  case VPSLLVQ => exact sim_VPSLLVQ h c
  case VPSLLW => exact sim_VPSLLW h c
  case VPSRAW => exact sim_VPSRAW h c
  case VPSRLD => exact sim_VPSRLD h c
  case VPSRLQ => exact sim_VPSRLQ h c
  case VPSRLVQ => exact sim_VPSRLVQ h c
  case VPSRLW => exact sim_VPSRLW h c
  case VPSUBW => exact sim_VPSUBW h c
  case VPTERNLOGQ => exact sim_VPTERNLOGQ h c
  case VPUNPCKHDQ => exact sim_VPUNPCKHDQ h c
  case VPUNPCKHQDQ => exact sim_VPUNPCKHQDQ h c
  case VPUNPCKHWD => exact sim_VPUNPCKHWD h c
  case VPUNPCKLDQ => exact sim_VPUNPCKLDQ h c
  case VPUNPCKLQDQ => exact sim_VPUNPCKLQDQ h c
  case VPUNPCKLWD => exact sim_VPUNPCKLWD h c
  case VPXOR => exact sim_VPXOR h c
  case VPXORQ => exact sim_VPXORQ h c
  case VSHUFI64X2 => exact sim_VSHUFI64X2 h c
  case VZEROUPPER => exact sim_VZEROUPPER h c
  case XOR => exact sim_XOR h c

end FrodoAsm.Bridge.X86
