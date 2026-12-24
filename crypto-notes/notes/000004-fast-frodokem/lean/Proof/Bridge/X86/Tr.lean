import Proof.Bridge.X86.Rel

/-!
# The instruction of the shared model for an instruction of the working model

`tr` has the operand shapes that the decoder of the working model gives, and no others.
-/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core Isa.X86 Isa.X86.Dec FrodoAsm.X86

/-- An address with a base register. -/
def ea : address_form → Option MemOp
  | Ea b none d => some { base := some b.toNat, disp := d }
  | Ea b (some (x, k)) d =>
    some { base := some b.toNat, index := some (x.toNat, 2 ^ k.toNat), disp := d }

def gbits : gpr_width → Nat
  | G64 => 64
  | G32 => 32

def vbits : vec_width → Nat
  | V512 => 512
  | V256 => 256
  | V128 => 128

/-! ## General registers -/

/-- A general register or memory of the size `z`. -/
def rm (z : gpr_width) : operand → Option Operand
  | GenReg r y => if y = z then some (.r r.toNat (gbits z)) else none
  | InMem w a => if w = gpr_mem_width z then (ea a).map fun m => .mem { m with size := gbits z / 8 } else none
  | _ => none

/-- The same, or a constant whose sign is extended. -/
def rmi (z : gpr_width) : operand → Option Operand
  | Imm8 i => some (immOf (gbits z) (i.signExtend 64))
  | Imm32 i => some (immOf (gbits z) (i.signExtend 64))
  | o => rm z o

def gsize : operand → gpr_width
  | GenReg _ z => z
  | InMem M32 _ => G32
  | _ => G64

def in_memory : operand → Bool
  | InMem .. => true
  | _ => false

/-- Two operands of a size in `zs`, one in memory at most. -/
def alu2 (m : SMn) (zs : List gpr_width) (d s : operand) : Option Instr :=
  if gsize d ∈ zs ∧ ¬ (in_memory d ∧ in_memory s) then
    (rm (gsize d) d).bind fun x => (rmi (gsize d) s).map fun y => sI m [x, y]
  else none

def shift64 (m : SMn) : operand → operand → Option Instr
  | GenReg r G64, Imm8 c => some (sI m [.r r.toNat 64, .imm (c.setWidth 64)])
  | _, _ => none

def cond : condition → CC
  | .IfNotZero => .ne
  | .IfZero => .e

/-! ## Vector registers -/

def at_size (w : mem_width) : operand → Option Operand
  | InMem y a => if y = w then (ea a).map .mem else none
  | _ => none

/-- A vector register or memory of the size `z`. -/
def vm (z : vec_width) : operand → Option Operand
  | VecReg r y => if y = z then some (.v r.toNat (vbits z)) else none
  | o => at_size (vec_mem_width z) o

/-- A general register or memory of the size `z`, in a vector instruction. -/
def gm (z : gpr_width) : operand → Option Operand
  | GenReg r y => if y = z then some (.r r.toNat (gbits z)) else none
  | o => at_size (gpr_mem_width z) o

def byte : operand → Option Operand
  | Imm8 c => some (.imm (c.setWidth 64))
  | _ => none

/-- A destination register of a size `z` in `zs`, and the operands `f z`. -/
def vto (m : VMn) (zs : List vec_width) (d : operand) (f : vec_width → List (Option Operand)) :
    Option Instr :=
  match d with
  | VecReg r z =>
    if z ∈ zs then (f z).mapM id |>.map fun l => vI m (.v r.toNat (vbits z) :: l) else none
  | _ => none

/-- A vector register of the size `z`. -/
def vr (z : vec_width) : operand → Option Operand
  | VecReg r y => if y = z then some (.v r.toNat (vbits z)) else none
  | _ => none

def v3 (m : VMn) (zs : List vec_width) (d a b : operand) : Option Instr :=
  vto m zs d fun z => [vr z a, vm z b]

def v3i (m : VMn) (zs : List vec_width) (d a b c : operand) : Option Instr :=
  vto m zs d fun z => [vr z a, vm z b, byte c]

def vshift (m : VMn) (zs : List vec_width) (d a c : operand) : Option Instr :=
  vto m zs d fun z => [vr z a, byte c]

/-- A source register of a size `z` in `zs`, the destination `f z` and the operands `l`. -/
def vfrom (m : VMn) (zs : List vec_width) (s : operand) (f : vec_width → Option Operand)
    (l : List (Option Operand)) : Option Instr :=
  match s with
  | VecReg r z =>
    if z ∈ zs then (f z).bind fun d => l.mapM id |>.map fun l => vI m (d :: .v r.toNat (vbits z) :: l)
    else none
  | _ => none

def vmove (m : VMn) (zs : List vec_width) (d s : operand) : Option Instr :=
  if in_memory d then vfrom m zs s (vm · d) [] else vto m zs d fun z => [vm z s]

def tr : instruction → Option Instr
  | ADD d s => alu2 .add [G64] d s
  | AND d s => alu2 .and [G64] d s
  | CMP d s => alu2 .cmp [G64] d s
  | SUB d s => alu2 .sub [G64, G32] d s
  | XOR d s => alu2 .xor [G64, G32] d s
  | MOV d s =>
    match d, s with
    | GenReg r G64, Imm64 i => some (sI .mov [.r r.toNat 64, .imm i])
    | GenReg r G32, Imm32 i => some (sI .mov [.r r.toNat 32, .imm (i.setWidth 64)])
    | _, GenReg .. | _, InMem .. => alu2 .mov [G64, G32] d s
    | _, _ => none
  | ANDN d a b =>
    match d, a with
    | GenReg d G64, GenReg a G64 =>
      (rm G64 b).map fun y => sI .andn [.r d.toNat 64, .r a.toNat 64, y]
    | _, _ => none
  | IMUL d s =>
    match d with
    | GenReg r G64 => (rm G64 s).map fun y => sI .imul [.r r.toNat 64, y]
    | _ => none
  | RORX d s c =>
    match d, c with
    | GenReg r G64, Imm8 c =>
      (rm G64 s).map fun y => sI .rorx [.r r.toNat 64, y, .imm (c.setWidth 64)]
    | _, _ => none
  | LEA d a =>
    match d with
    | GenReg r G64 => (ea a).map fun m => sI .lea [.r r.toNat 64, .mem m]
    | _ => none
  | SAR d c => shift64 .sar d c
  | SHL d c => shift64 .shl d c
  | SHR d c => shift64 .shr d c
  | JCC c o =>
    match o with
    | Imm8 i => some (sI (.jcc (cond c)) [.rel (i.signExtend 64)])
    | Imm32 i => some (sI (.jcc (cond c)) [.rel (i.signExtend 64)])
    | _ => none
  | RET => some (sI .ret [])
  | ENDBR64 => some (sI .nop [])
  | VAESENC d a b => v3 .vaesenc [V128, V256, V512] d a b
  | VAESENCLAST d a b => v3 .vaesenclast [V128, V256, V512] d a b
  | VPADDW d a b => v3 .vpaddw [V128, V256, V512] d a b
  | VPANDN d a b => v3 .vpandn [V256] d a b
  | VPCMPGTW d a b => v3 .vpcmpgtw [V256] d a b
  | VPDPWSSD d a b => v3 .vpdpwssd [V256, V512] d a b
  | VPERMI2W d a b => v3 .vpermi2w [V256, V512] d a b
  | VPMULLW d a b => v3 .vpmullw [V256] d a b
  | VPOR d a b => v3 .vpor [V256] d a b
  | VPROLVQ d a b => v3 .vprolvq [V256, V512] d a b
  | VPSHUFB d a b => v3 .vpshufb [V256] d a b
  | VPSLLVQ d a b => v3 .vpsllvq [V256] d a b
  | VPSRLVQ d a b => v3 .vpsrlvq [V256] d a b
  | VPSUBW d a b => v3 .vpsubw [V256, V512] d a b
  | VPUNPCKHDQ d a b => v3 .vpunpckhdq [V256, V512] d a b
  | VPUNPCKHQDQ d a b => v3 .vpunpckhqdq [V128, V256, V512] d a b
  | VPUNPCKHWD d a b => v3 .vpunpckhwd [V256, V512] d a b
  | VPUNPCKLDQ d a b => v3 .vpunpckldq [V256, V512] d a b
  | VPUNPCKLQDQ d a b => v3 .vpunpcklqdq [V256, V512] d a b
  | VPUNPCKLWD d a b => v3 .vpunpcklwd [V256, V512] d a b
  | VPXOR d a b => v3 .vpxor [V128, V256] d a b
  | VPXORQ d a b => v3 .vpxorq [V128, V256, V512] d a b
  | VPBLENDD d a b c => v3i .vpblendd [V256] d a b c
  | VPERM2I128 d a b c => v3i .vperm2i128 [V256] d a b c
  | VPTERNLOGQ d a b c => v3i .vpternlogq [V128, V256, V512] d a b c
  | VSHUFI64X2 d a b c => v3i .vshufi64x2 [V256, V512] d a b c
  | VPROLQ d a c => vshift .vprolq [V128, V256, V512] d a c
  | VPSLLD d a c => vshift .vpslld [V256, V512] d a c
  | VPSLLQ d a c => vshift .vpsllq [V256] d a c
  | VPSLLW d a c => vshift .vpsllw [V256] d a c
  | VPSRAW d a c => vshift .vpsraw [V256] d a c
  | VPSRLD d a c => vshift .vpsrld [V256, V512] d a c
  | VPSRLQ d a c => vshift .vpsrlq [V256] d a c
  | VPSRLW d a c => vshift .vpsrlw [V256] d a c
  | VPSHUFD d a c => vto .vpshufd [V256, V512] d fun z => [vm z a, byte c]
  | VMOVDQA d s => vto .vmovdqa [V128] d fun z => [vr z s]
  | VMOVDQA64 d s => vto .vmovdqa64 [V128, V256, V512] d fun z => [vr z s]
  | VMOVDQU d s => vmove .vmovdqu [V128, V256] d s
  | VMOVDQU64 d s => vmove .vmovdqu64 [V128, V256, V512] d s
  | VMOVD d s => vto .vmovd [V128] d fun _ => [gm G32 s]
  | VMOVQ d s =>
    match d with
    | VecReg .. => vto .vmovq [V128] d fun _ => [gm G64 s]
    | _ => vfrom .vmovq [V128] s (fun _ => gm G64 d) []
  | VPMOVDW d s => vto .vpmovdw [V256] d fun _ => [vr V512 s]
  | VBROADCASTI128 d s => vto .vbroadcasti128 [V256] d fun _ => [at_size M128 s]
  | VBROADCASTI32X4 d s => vto .vbroadcasti32x4 [V256, V512] d fun _ => [at_size M128 s]
  | VPBROADCASTW d s => vto .vpbroadcastw [V256] d fun _ => [at_size M16 s]
  | VPBROADCASTD d s => vto .vpbroadcastd [V256, V512] d fun _ => [at_size M32 s]
  | VPBROADCASTQ d s =>
    match s with
    | VecReg .. => vto .vpbroadcastq [V256] d fun _ => [vr V128 s]
    | GenReg .. => vto .vpbroadcastq [V256, V512] d fun _ => [gm G64 s]
    | _ => vto .vpbroadcastq [V128, V256, V512] d fun _ => [at_size M64 s]
  | VEXTRACTI128 d s c => vfrom .vextracti128 [V256] s (fun _ => vm V128 d) [byte c]
  | VEXTRACTI32X4 d s c => vfrom .vextracti32x4 [V256, V512] s (fun _ => vm V128 d) [byte c]
  | VINSERTI128 d a b c => vto .vinserti128 [V256] d fun z => [vr z a, vm V128 b, byte c]
  | VPINSRQ d a b c => vto .vpinsrq [V128] d fun z => [vr z a, gm G64 b, byte c]
  | VZEROUPPER => some (vI .vzeroupper [])

end FrodoAsm.Bridge.X86
