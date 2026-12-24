import Small.Bridge.Rel
/-! x86-64 instructions as operations. Registers 0 to 15: rax, rcx, rdx, rbx, rsp, rbp, rsi, rdi, r8 to r15; 32 to 47: xmm0 to xmm15. -/
namespace Small.X64
open Bridge
open Isa Isa.Core

def cond : X86.CC → Option Cond
  | .b => some .lt | .ae => some .ge | .e => some .eq | .ne => some .ne | .be => some .le | .a => some .gt | _ => none
def adr (m : MemOp) : Option Adr :=
  match m.base, m.index, m.sym, m.rel, m.bcast with
  | some b, none, none, false, false => if b < 16 then some ⟨b, none, 0, m.disp.toNat⟩ else none
  | some b, some (x, k), none, false, false =>
    if b < 16 ∧ x < 16 ∧ (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) then some ⟨b, some x, k.log2, m.disp.toNat⟩ else none
  | _, _, _, _, _ => none
/-- An operand of w bits. A constant of 32 bits is extended by its sign if sx. -/
def src (w : Nat) (sx : Bool) : Operand → Option Src
  | .r n b => if b = w ∧ n < 16 then some (.reg n) else none
  | .mem m => if 8 * m.size = w then (adr m).map .mem else none
  | .imm v => some (.imm (if w = 32 ∧ sx then (v.setWidth 32 |>.signExtend 64).toNat else v.toNat))
  | _ => none
def wide (w : Nat) : Bool := w = 32 ∨ w = 64
def alu (op : Alu) (d w : Nat) (b : Operand) : Option Mop := if d < 16 ∧ wide w then (src w true b).map (.alu op w d d) else none
def shift (op : Alu) (d w : Nat) : Operand → Option Mop
  | .imm c => if d < 16 ∧ wide w ∧ (c.toNat % w = 0 → w = 64) then some (.alu op w d d (.imm c.toNat)) else none
  | .r n b => if (n = 1 ∧ b = 8) ∧ d < 16 ∧ wide w ∧ (op = .rol → w = 64) then some (.alu op w d d (.reg 1)) else none
  | _ => none
def scalar : X86.SMn → List Operand → Option Mop
  | .nop, l => if l = [] then some (.jump none 0) else none
  | .add, [.r d w, b] => alu .add d w b
  | .sub, [.r d w, b] => alu .sub d w b
  | .and, [.r d w, b] => alu .and d w b
  | .or, [.r d w, b] => alu .or d w b
  | .xor, [.r d w, b] => alu .xor d w b
  | .not, [.r d w] => if d < 16 ∧ wide w then some (.alu .xor w d d (.imm (2 ^ 64 - 1))) else none
  | .imul, [.r d w, b] => if b matches .imm _ then none else alu .mul d w b
  | .imul, [.r d w, .r a u, .imm c] => if d < 16 ∧ a < 16 ∧ wide w ∧ u = w then (src w true (.imm c)).map (.alu .mul w d a) else none
  | .shl, [.r d w, c] => shift .shl d w c
  | .shr, [.r d w, c] => shift .shr d w c
  | .rol, [.r d w, c] => shift .rol d w c
  | .mul, [.r b w] => if b < 16 ∧ w = 64 then some (.mul2 2 0 b) else none
  | .div, [.r b w] => if b < 16 ∧ w = 64 then some (.div2 2 0 b) else none
  | .cmp, [.r a w, b] => if a < 16 ∧ w = 64 then (src 64 true b).map (.cmp a) else none
  | .mov, [.r d w, b] => if d < 16 ∧ wide w then (src w false b).map (.get (w / 8) d) else none
  | .mov, [.mem m, .r r w] => if r < 16 ∧ (w = 8 ∨ w = 16 ∨ wide w) ∧ 8 * m.size = w then (adr m).map (.put m.size · r) else none
  | .movzx, [.r d w, .r r u] => if d < 16 ∧ r < 16 ∧ wide w ∧ (u = 8 ∨ u = 16) then some (.get (u / 8) d (.reg r)) else none
  | .movzx, [.r d w, .mem m] => if d < 16 ∧ wide w ∧ (m.size = 1 ∨ m.size = 2) then (adr m).map (.get m.size d <| .mem ·) else none
  | .lea, [.r d w, .mem m] =>
    if ¬ (d < 16 ∧ w = 64) then none else
    if m.rel ∧ m.base = none ∧ m.index = none ∧ m.sym = none then some (.near d m.disp.toNat) else (adr m).map (.lea d)
  | .cmov c, [.r d w, .r r u] => if d < 16 ∧ r < 16 ∧ w = 64 ∧ u = 64 then (cond c).map (.pick · d (.reg r) (.reg d)) else none
  | .set c, [.r d w] => if d < 16 ∧ w = 8 then (cond c).map (.setb · d) else none
  | .jmp, [.rel o] => some (.jump none o.toNat)
  | .jcc c, [.rel o] => (cond c).map fun c => .jump (some c) o.toNat
  | .push, [.r r w] => if r < 16 ∧ w = 64 then some (.push 4 8 r) else none
  | .pop, [.r r w] => if r < 16 ∧ r ≠ 4 ∧ w = 64 then some (.pop 4 8 r) else none
  | .call, [.rel o] => some (.call (some 4) (.imm o.toNat))
  | .call, [.r r w] => if r < 16 ∧ w = 64 then some (.call (some 4) (.reg r)) else none
  | .ret, l => if l = [] then some (.ret (some 4)) else none
  | _, _ => none
def packed : X86.VMn → Option (Alu × Nat)
  | .paddw => some (.add, 16) | .paddd => some (.add, 32) | .paddq => some (.add, 64)
  | .psubw => some (.sub, 16) | .psubd => some (.sub, 32) | .psubq => some (.sub, 64)
  | .pmullw => some (.mul, 16) | .pand => some (.and, 64) | .por => some (.or, 64) | .pxor => some (.xor, 64) | _ => none
def moved : X86.VMn → Option (Alu × Nat)
  | .psllw => some (.shl, 16) | .pslld => some (.shl, 32) | .psllq => some (.shl, 64)
  | .psrlw => some (.shr, 16) | .psrld => some (.shr, 32) | .psrlq => some (.shr, 64) | _ => none
def vector : X86.VMn → List Operand → Option Mop
  | .movdqu, [.v d 128, .mem m] => if d < 16 then (adr m).map (.get 16 (32 + d) <| .mem ·) else none
  | .movdqu, [.mem m, .v r 128] => if r < 16 then (adr m).map (.put 16 · (32 + r)) else none
  | .movdqa, [.v d 128, .v r 128] => if d < 16 ∧ r < 16 then some (.get 16 (32 + d) (.reg (32 + r))) else none
  | .movq, [.v d 128, .r r 64] => if d < 16 ∧ r < 16 then some (.get 8 (32 + d) (.reg r)) else none
  | .movq, [.v d 128, .mem m] => if d < 16 then (adr m).map (.get 8 (32 + d) <| .mem ·) else none
  | .movq, [.r d 64, .v r 128] => if d < 16 ∧ r < 16 then some (.get 8 d (.reg (32 + r))) else none
  | .pshufd, [.v d 128, .v r 128, .imm c] => if d < 16 ∧ r < 16 ∧ c = 0 then some (.dup 32 (32 + d) (32 + r)) else none
  | .punpcklqdq, [.v d 128, .v r 128] => if d < 16 ∧ r = d then some (.dup 64 (32 + d) (32 + d)) else none
  | m, [.v d 128, .v r 128] => if d < 16 ∧ r < 16 then (packed m).map fun x => .vec x.1 x.2 (32 + d) (32 + d) (.reg (32 + r)) else none
  | m, [.v d 128, .imm c] => (moved m).bind fun x =>
    if d < 16 ∧ c.toNat < x.2 then some (.vec x.1 x.2 (32 + d) (32 + d) (.imm c.toNat)) else none
  | _, _ => none
/-- The operation that the instruction does, if there is one. -/
def of (i : Instr) : Option Mop :=
  match i.mn with
  | .s m => if i.mask = 0 then scalar m i.ops else none
  | .v m => if i.mask = 0 ∧ i.zero = false then vector m i.ops else none
  | _ => none
def decode (w : Nat) : Option (Mop × Nat) :=
  (X86.decode (spell w 15)).bind fun x => if 0 < x.2 ∧ x.2 ≤ 15 then (of x.1).map (·, x.2) else none
def target : Target := ⟨decode, 15, 4, 15, true, [7, 6, 2, 1, 8, 9], [0, 1, 2, 6, 7, 8, 9, 10, 11] ++ List.range' 32 16,
  [3, 12, 13, 14]⟩

end Small.X64
