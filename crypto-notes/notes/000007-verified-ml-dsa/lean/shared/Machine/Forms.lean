import Isa.Instr
/-! The forms of instruction that the compiler writes. -/
namespace Machine
open Isa Isa.Core

/-- On vector registers: moves, lane-wise addition, subtraction and logic, products of 16 bits, shifts by a constant, and broadcasts. -/
def listed (i : Instr) : Bool := i.mask == 0 && match i.mn with
  | .s m => (m matches .nop | .mov | .movzx | .lea | .add | .sub | .and | .or | .xor | .not | .cmp | .mul | .imul | .div | .shl | .shr | .rol
      | .cmov _ | .set _ | .jmp | .jcc _ | .push | .pop | .call | .ret)
  | .v m => (m matches .movdqa | .movdqu | .movq | .paddw | .paddd | .paddq | .psubw | .psubd | .psubq | .pand | .por | .pxor | .pmullw
      | .pshufd | .punpcklqdq) ||
    (m matches .psllw | .pslld | .psllq | .psrlw | .psrld | .psrlq) && (i.ops matches [_, .imm _])
  | .a j => (j matches .nop | .movw .. | .adr _ | .addsub .. | .logic .. | .bitfield .ubfm .. | .extr .. | .shiftv .lsl .. | .shiftv .lsr ..
      | .madd false .. | .mulh false .. | .udiv .. | .csel .csel .. | .csel .csinc .. | .ld _ false .. | .st .. | .b | .bcond _ | .bl | .br true _ | .ret
      | .vldr .. | .vstr .. | .v3 .add .. | .v3 .sub .. | .v3 .and .. | .v3 .orr .. | .v3 .eor .. | .v3 .mul ⟨16, _⟩ .. | .dupGen .. | .umov ..
      | .vshift .shl .. | .vshift .ushr ..)
  | .micro _ => false
/-- Of the words w that the model reads as an AArch64 no-op, only bti c. -/
def plain (i : Instr) (w : Nat) : Bool := !(i.mn matches .a .nop) || w == 0xd503245f

end Machine
