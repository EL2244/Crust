import TCB.Observer
import Isa.Sem
import Isa.CmovLoad
/-! # The forms of instructions that the code uses

The processor model has many more forms than the code uses. The rules of `observer` and the statements on modes were checked for those listed here. -/
namespace PQ
open Isa Isa.Core

def scalar (m : X86.SMn) : Bool := m matches
    .nop | .ud | .lfence | .mov | .movzx | .lea | .add | .sub | .sbb | .cmp | .neg | .inc | .dec | .imul | .and | .or | .xor | .test | .andn
    | .shl | .shr | .rorx | .pext | .lzcnt | .popcnt | .push | .call | .ret | .jmp | .jcc _ | .cmov _

def vector (m : X86.VMn) : Bool := m matches
    .kandw | .korw | .kxorq | .kxnorw | .knotb | .knotw | .kmovb | .kmovw | .kmovd | .kmovq | .kortestb | .kortestw | .pxor | .prefetcht0 | .vzeroupper | .ldmxcsr
    | .stmxcsr | .vmovdqa | .vmovdqa64 | .vmovdqu | .vmovdqu64 | .vmovq | .vmovd | .vmovhps | .vmovshdup | .vmovsldup | .vpinsrq | .vpextrd | .vpextrq
    | .vpbroadcastb | .vpbroadcastw | .vpbroadcastd | .vpbroadcastq | .vbroadcasti128 | .vbroadcasti32x4 | .vinserti128 | .vinserti32x4 | .vextracti128
    | .vextracti32x4 | .vextracti64x2 | .vextracti64x4 | .vpaddb | .vpaddw | .vpaddd | .vpaddq | .vpsubb | .vpsubw | .vpsubd | .vpsubq | .vpsubusb | .vpminub
    | .vpmaxub | .vpminud | .vpackuswb | .vpackusdw | .vpacksswb | .vpabsd | .vpmuludq | .vpmuldq | .vpmulld | .vpand | .vpandd | .vpandn | .vpor | .vpord | .vpxor
    | .vpxord | .vpxorq | .vpternlogd | .vpternlogq | .vpsllw | .vpslld | .vpsllq | .vpsrlw | .vpsrld | .vpsrlq | .vpsraw | .vpsllvd | .vpsllvq | .vpsrlvq | .vprolq
    | .vprolvq | .vpsrldq | .vpcmpeqb | .vpcmpeqw | .vpcmpeqd | .vpcmpeqq | .vpcmpgtb | .vpcmpgtw | .vpcmpgtd | .vpcmpb | .vpcmpd | .vpcmpub | .vpcmpuw | .vpcmpud
    | .vptestmb | .vptestmd | .vptest | .vpmovmskb | .vmovmskps | .vpmovzxbw | .vpmovzxbd | .vpmovzxbq | .vpmovzxwd | .vpmovzxwq | .vpmovsxbd | .vpblendd | .vpblendw
    | .vpblendvb | .vblendvpd | .vpblendmw | .vpblendmq | .vpunpcklbw | .vpunpckhbw | .vpunpcklwd | .vpunpckhwd | .vpunpckldq | .vpunpckhdq | .vpunpcklqdq
    | .vpunpckhqdq | .vpshufb | .vpshufd | .vshufps | .vperm2i128 | .vshufi64x2 | .vpermb | .vpermw | .vpermd | .vpermq | .vpermi2d | .vpermi2q | .vpermt2d
    | .vpmultishiftqb | .vpmullw | .vpmulhw | .vpmulhuw | .vpmulhrsw | .vpmaddwd | .vpmaddubsw | .vpdpwssd | .vpackssdw | .vpabsw | .vpminuw | .vpmaxuw | .vpsrlvw
    | .vprold | .vpcompressb | .vpcompressw | .vpcompressd | .kunpckbw | .kunpckwd | .kunpckdq

def lanewise (op : A64.V3) : Bool := op matches
    .add | .sub | .mul | .mla | .mls | .and | .orr | .eor | .bic | .bit | .bif | .cmeq | .cmhi | .cmhs | .cmge | .cmtst | .ushl | .addp
    | .zip1 | .zip2 | .uzp1 | .uzp2 | .trn1 | .trn2 | .sqdmulh | .sqrdmulh | .uhadd | .umax | .umin

def arm : A64.Ins → Bool
  | .v3 op .. | .v3el op .. => lanewise op
  | .vlong op .. | .vlongEl op .. => (op matches .smull | .smlal | .umlsl | .uaddl | .ssubl | .uaddw | .saddw | .usubw | .ssubw)
  | .vshift op .. => (op matches .shl | .ushr | .usra | .ssra | .sli | .sri | .ushll | .sshll | .rshrn | .urshr)
  | .vunary op .. => (op matches .neg | .abs | .cnt | .cmeq0)
  | i => i matches
    .nop | .udf | .movw .. | .addsub .. | .logic .. | .bitfield .ubfm .. | .extr .. | .madd false .. | .csel .. | .ccmp .. | .ld _ false .. | .st .. | .ldp .. | .stp ..
    | .b | .bl | .ret | .bcond _ | .cbz .. | .tbz .. | .adr _ | .prfm _ | .mrs .. | .msr .. | .msrImm .. | .barrier _
    | .vldr .. | .vstr .. | .vldp .. | .vstp .. | .ld1 .. | .ld1r .. | .ldn .. | .stn .. | .addhn .. | .across .. | .movi .. | .vimm false ..
    | .dupEl .. | .dupGen .. | .umov .. | .fmovGen .. | .vext .. | .tbl false .. | .sha3 ..

def listed : Mn → Bool
  | .s m => scalar m
  | .v m => vector m
  | .a i => arm i
  | .micro _ => false

/-- The instruction is listed, is not `imul` with one operand (which gives the high half), does not shift a general register by a register, jumps or
calls only to a label, and is no `cmov` from memory. -/
def Plain (i : Instr) : Prop :=
  listed i.mn = true ∧ (i.mn = .s .imul → i.ops.length ≠ 1) ∧ Shows.shiftCount i = [] ∧ i.exempt = false ∧
    (i.mn = .s .jmp ∨ i.mn = .s .call → ∃ s, i.ops = [.label s]) ∧ i.cmovLoad = false

end PQ
