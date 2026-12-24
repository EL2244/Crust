import Proof.Model.X86.WideStep

/-!
# The x86-64 decoder

The decoder reads the encodings that the routines use: an instruction on general registers with
at most one REX prefix, and a vector instruction with a VEX or an EVEX prefix. It refuses masks,
embedded broadcast, embedded rounding and addresses without a base register. It works on the bytes
as numbers, one byte after another, so what it gives does not depend on the bytes that it leaves.
-/

namespace FrodoAsm.X86

/-! ## Reading bytes -/

/-- A reader has an instruction, or refuses, or goes on according to the next byte. -/
inductive reader where
  | done (i : instruction)
  | fail
  | next (k : Nat → reader)

open reader

/-- `f n`, written so that Lean's kernel computes `n` once, before it goes into `f`. -/
def computed {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with
  | 0 => f 0
  | m + 1 => f (m + 1)

/-- What a reader gives on some bytes, and the bytes that it leaves. -/
def reader.run : reader → List (BitVec 8) → Option (instruction × List (BitVec 8))
  | done i, l => some (i, l)
  | fail, _ => none
  | next _, [] => none
  | next k, b :: l => computed b.toNat fun n => (k n).run l

/-- The reader `r` where `c` holds, and a refusal elsewhere. -/
def only (c : Bool) (r : reader) : reader := if c then r else fail

/-- The reader `r` after the byte `b`. -/
def after_byte (b : Nat) (r : reader) : reader := next fun n => only (n == b) r

/-- Four bytes as a number, the lowest byte first. -/
def four_bytes (k : Nat → reader) : reader :=
  next fun a => next fun b => next fun c => next fun d =>
    k (a + 0x100 * b + 0x10000 * c + 0x1000000 * d)

/-- An immediate of 8 bits. -/
def imm8 (k : operand → reader) : reader := next fun n => k (Imm8 (.ofNat 8 n))

/-- An immediate of 32 bits. -/
def imm32 (k : operand → reader) : reader := four_bytes fun n => k (Imm32 (.ofNat 32 n))

/-- An immediate of 64 bits. -/
def imm64 (k : operand → reader) : reader :=
  four_bytes fun lo => four_bytes fun hi => k (Imm64 (.ofNat 64 (lo + 0x100000000 * hi)))

/-- The bit `k` of `n`, as a number. -/
def bit (n k : Nat) : Nat := n >>> k % 2

/-- The signed number that `n` is in `bits` bits, times `k`, as a word of 64 bits. -/
def signed_times (bits n k : Nat) : BitVec 64 :=
  .ofNat 64 (k * if n < 2 ^ (bits - 1) then n else n + 2 ^ 64 - 2 ^ bits)

/-! ## Prefixes and operands -/

/-- What the prefix of an instruction says, with the inverted fields of VEX and EVEX set right. -/
structure prefix_fields where
  /-- What is added to the register field of the ModRM byte. -/
  r : Nat
  /-- What is added to the index field of the SIB byte. -/
  x : Nat
  /-- What is added to the field that names the base or the other register. -/
  b : Nat
  /-- The bit W. -/
  w : Bool
  /-- The register that the prefix itself names, which is 0 where the instruction has none. -/
  v : Nat := 0
  /-- The vector length. -/
  z : vec_width := V128
  /-- The prefix is EVEX. -/
  evex : Bool := false

/-- The general register `n` at the width `z`. -/
def gpr_at (z : gpr_width) (n : Nat) : operand := GenReg (.ofNat 4 n) z

/-- The vector register `n` at the width `z`. -/
def vec_at (z : vec_width) (n : Nat) : operand := VecReg (.ofNat 5 n) z

/-- The displacement for the field `mod` of the ModRM byte, where one of 8 bits counts in units of
`unit` bytes. -/
def displacement (mod unit : Nat) (k : BitVec 64 → reader) : reader :=
  match mod with
  | 0 => k 0
  | 1 => next fun n => k (signed_times 8 n unit)
  | _ => four_bytes fun n => k (signed_times 32 n 1)

/-- The address that the ModRM byte `m` and the bytes after it give. -/
def address (p : prefix_fields) (unit m : Nat) (k : address_form → reader) : reader :=
  let at_base (base : Nat) (index : Option (BitVec 4 × BitVec 2)) :=
    only (m / 64 != 0 || base != 5) <| displacement (m / 64) unit fun d =>
      k (Ea (.ofNat 4 (base + p.b)) index d)
  if m % 8 == 4 then
    next fun sib =>
      let index := sib / 8 % 8 + p.x
      if index == 4 then at_base (sib % 8) none
      else at_base (sib % 8) (some (.ofNat 4 index, .ofNat 2 (sib / 64)))
  else at_base (m % 8) none

/-- The ModRM byte. The number in its register field goes to `k`, with the other operand: a register
by `reg` or memory of the width `mem`, whichever the instruction allows. Under EVEX a displacement
of 8 bits counts in units of the width of the memory. -/
def modrm (p : prefix_fields) (reg : Option (Nat → operand)) (mem : Option mem_width)
    (k : Nat → operand → reader) : reader :=
  next fun m =>
    let n := m / 8 % 8 + p.r
    if m / 64 == 3 then
      match reg with
      | some f => k n (f (m % 8 + p.b + if p.evex then 2 * p.x else 0))
      | none => fail
    else
      match mem with
      | some w => address p (if p.evex then mem_bits w / 8 else 1) m fun a => k n (InMem w a)
      | none => fail

/-- The ModRM byte, whose other operand is a general register or memory of the width `z`. -/
def modrm_gpr (p : prefix_fields) (z : gpr_width) (k : Nat → operand → reader) : reader :=
  modrm p (some (gpr_at z)) (some (gpr_mem_width z)) k

/-- The ModRM byte, whose other operand is a vector register or memory of the width `z`. -/
def modrm_vec (p : prefix_fields) (z : vec_width) (k : Nat → operand → reader) : reader :=
  modrm p (some (vec_at z)) (some (vec_mem_width z)) k

/-! ## Instructions on general registers -/

/-- The arithmetic instruction of the number `n`, which an opcode or a ModRM byte holds. -/
def arithmetic (wide : Bool) (n : Nat) (d s : operand) : reader :=
  match n with
  | 0 => only wide (done (ADD d s))
  | 4 => only wide (done (AND d s))
  | 5 => done (SUB d s)
  | 6 => done (XOR d s)
  | 7 => only wide (done (CMP d s))
  | _ => fail

/-- The shift of the number `n`, which a ModRM byte holds. -/
def shift (n : Nat) (d c : operand) : reader :=
  match n with
  | 4 => done (SHL d c)
  | 5 => done (SHR d c)
  | 7 => done (SAR d c)
  | _ => fail

/-- The instruction of the opcode `op` on general registers. -/
def general (p : prefix_fields) (op : Nat) : reader :=
  let z := if p.w then G64 else G32
  if op < 0x40 then
    match op % 8 with
    | 1 => modrm_gpr p z fun n o => arithmetic p.w (op / 8) o (gpr_at z n)
    | 3 => modrm_gpr p z fun n o => arithmetic p.w (op / 8) (gpr_at z n) o
    | 5 => imm32 fun i => arithmetic p.w (op / 8) (gpr_at z 0) i
    | _ => fail
  else if op / 8 == 0xb8 / 8 then
    (if p.w then imm64 else imm32) fun i => done (MOV (gpr_at z (op % 8 + p.b)) i)
  else
    match op with
    | 0x81 => modrm_gpr p z fun n o => imm32 fun i => arithmetic p.w (n % 8) o i
    | 0x83 => modrm_gpr p z fun n o => imm8 fun i => arithmetic p.w (n % 8) o i
    | 0x89 => modrm_gpr p z fun n o => done (MOV o (gpr_at z n))
    | 0x8b => modrm_gpr p z fun n o => done (MOV (gpr_at z n) o)
    | 0x8d => only p.w <| next fun m => only (m / 64 != 3) <| address p 1 m fun a =>
        done (LEA (gpr_at G64 (m / 8 % 8 + p.r)) a)
    | 0xc1 => only p.w <| modrm p (some (gpr_at G64)) none fun n o => imm8 (shift (n % 8) o)
    | 0xd1 => only p.w <| modrm p (some (gpr_at G64)) none fun n o => shift (n % 8) o (Imm8 1)
    | _ => fail

/-- The instruction after the REX prefix `rex`. -/
def after_rex (rex : Nat) : reader :=
  let p : prefix_fields :=
    { r := 8 * bit rex 2, x := 8 * bit rex 1, b := 8 * bit rex 0, w := bit rex 3 == 1 }
  next fun op =>
    if op == 0x0f then
      only p.w <| after_byte 0xaf <| modrm_gpr p G64 fun n o => done (IMUL (gpr_at G64 n) o)
    else general p op

/-! ## Vector instructions -/

section
variable (p : prefix_fields)

/-- The reader `r` where the vector length is one of `zs`. -/
def lengths (zs : List vec_width) (r : reader) : reader := only (zs.contains p.z) r

/-- The same for an instruction that takes no register from its prefix. -/
def lengths_alone (zs : List vec_width) (r : reader) : reader := only (p.v == 0) (lengths p zs r)

/-- A destination, a source named by the prefix, and a source in a register or in memory. -/
def three (zs : List vec_width) (f : operand → operand → operand → instruction) : reader :=
  lengths p zs <| modrm_vec p p.z fun n o => done (f (vec_at p.z n) (vec_at p.z p.v) o)

/-- The same with an immediate. -/
def three_imm (zs : List vec_width) (f : operand → operand → operand → operand → instruction) :
    reader :=
  lengths p zs <| modrm_vec p p.z fun n o => imm8 fun i =>
    done (f (vec_at p.z n) (vec_at p.z p.v) o i)

/-- A destination register, and a source that is a register by `reg` or memory of the width `mem`. -/
def into (zs : List vec_width) (reg : Option (Nat → operand)) (mem : Option mem_width)
    (f : operand → operand → instruction) : reader :=
  lengths_alone p zs <| modrm p reg mem fun n o => done (f (vec_at p.z n) o)

/-- A source register, and a destination that is a register by `reg` or memory of the width `mem`. -/
def out_of (zs : List vec_width) (reg : Option (Nat → operand)) (mem : Option mem_width)
    (f : operand → operand → instruction) : reader :=
  lengths_alone p zs <| modrm p reg mem fun n o => done (f o (vec_at p.z n))

/-- A shift by an immediate, which `f` chooses by the register field of the ModRM byte. The prefix
names the destination. -/
def shift_imm (zs : List vec_width) (f : Nat → Option (operand → operand → operand → instruction)) :
    reader :=
  lengths p zs <| modrm p (some (vec_at p.z)) none fun n o =>
    match f (n % 8) with
    | some g => imm8 fun i => done (g (vec_at p.z p.v) o i)
    | none => fail

/-- A shuffle of a source in a register or in memory by an immediate. -/
def shuffle_imm (zs : List vec_width) (f : operand → operand → operand → instruction) : reader :=
  lengths_alone p zs <| modrm_vec p p.z fun n o => imm8 fun i => done (f (vec_at p.z n) o i)

/-- The extraction of 128 bits of a register, chosen by an immediate. -/
def extract (zs : List vec_width) (f : operand → operand → operand → instruction) : reader :=
  lengths_alone p zs <| modrm_vec p V128 fun n o => imm8 fun i => done (f o (vec_at p.z n) i)

/-- The instruction under VEX of an opcode map, an implied prefix and an opcode. -/
def vex_instruction (map pp op : Nat) : reader :=
  let here := some (vec_at p.z)
  let whole := some (vec_mem_width p.z)
  match map, pp, op with
  | 1, 0, 0x77 => lengths_alone p [V128] (done VZEROUPPER)
  | 1, 1, 0x61 => three p [V256] VPUNPCKLWD
  | 1, 1, 0x62 => three p [V256] VPUNPCKLDQ
  | 1, 1, 0x65 => three p [V256] VPCMPGTW
  | 1, 1, 0x69 => three p [V256] VPUNPCKHWD
  | 1, 1, 0x6a => three p [V256] VPUNPCKHDQ
  | 1, 1, 0x6c => three p [V256] VPUNPCKLQDQ
  | 1, 1, 0x6d => three p [V128, V256] VPUNPCKHQDQ
  | 1, 1, 0x6e =>
    if p.w then into p [V128] (some (gpr_at G64)) (some M64) VMOVQ
    else into p [V128] (some (gpr_at G32)) (some M32) VMOVD
  | 1, 1, 0x6f => into p [V128] here none VMOVDQA
  | 1, 1, 0x70 => shuffle_imm p [V256] VPSHUFD
  | 1, 1, 0x71 =>
    shift_imm p [V256] fun | 2 => some VPSRLW | 4 => some VPSRAW | 6 => some VPSLLW | _ => none
  | 1, 1, 0x72 => shift_imm p [V256] fun | 2 => some VPSRLD | 6 => some VPSLLD | _ => none
  | 1, 1, 0x73 => shift_imm p [V256] fun | 2 => some VPSRLQ | 6 => some VPSLLQ | _ => none
  | 1, 1, 0x7e => only p.w <| out_of p [V128] (some (gpr_at G64)) (some M64) VMOVQ
  | 1, 1, 0x7f => out_of p [V128] here none VMOVDQA
  | 1, 1, 0xd5 => three p [V256] VPMULLW
  | 1, 1, 0xd6 => out_of p [V128] none (some M64) VMOVQ
  | 1, 1, 0xdf => three p [V256] VPANDN
  | 1, 1, 0xeb => three p [V256] VPOR
  | 1, 1, 0xef => three p [V128, V256] VPXOR
  | 1, 1, 0xf9 => three p [V256] VPSUBW
  | 1, 1, 0xfd => three p [V128, V256] VPADDW
  | 1, 2, 0x6f => into p [V128, V256] here whole VMOVDQU
  | 1, 2, 0x7e => into p [V128] none (some M64) VMOVQ
  | 1, 2, 0x7f => out_of p [V128, V256] here whole VMOVDQU
  | 2, 0, 0xf2 => only p.w <| lengths p [V128] <| modrm_gpr p G64 fun n o =>
      done (ANDN (gpr_at G64 n) (gpr_at G64 p.v) o)
  | 2, 1, 0x00 => three p [V256] VPSHUFB
  | 2, 1, 0x45 => only p.w <| three p [V256] VPSRLVQ
  | 2, 1, 0x47 => only p.w <| three p [V256] VPSLLVQ
  | 2, 1, 0x58 => only (!p.w) <| into p [V256] none (some M32) VPBROADCASTD
  | 2, 1, 0x59 => only (!p.w) <|
      into p [V128, V256] (if p.z = V256 then some (vec_at V128) else none) (some M64) VPBROADCASTQ
  | 2, 1, 0x5a => only (!p.w) <| into p [V256] none (some M128) VBROADCASTI128
  | 2, 1, 0x79 => only (!p.w) <| into p [V256] none (some M16) VPBROADCASTW
  | 2, 1, 0xdc => three p [V128, V256] VAESENC
  | 2, 1, 0xdd => three p [V128, V256] VAESENCLAST
  | 3, 1, 0x02 => only (!p.w) <| three_imm p [V256] VPBLENDD
  | 3, 1, 0x22 => only p.w <| lengths p [V128] <| modrm_gpr p G64 fun n o => imm8 fun i =>
      done (VPINSRQ (vec_at V128 n) (vec_at V128 p.v) o i)
  | 3, 1, 0x38 => only (!p.w) <| lengths p [V256] <| modrm_vec p V128 fun n o => imm8 fun i =>
      done (VINSERTI128 (vec_at V256 n) (vec_at V256 p.v) o i)
  | 3, 1, 0x39 => only (!p.w) <| extract p [V256] VEXTRACTI128
  | 3, 1, 0x46 => only (!p.w) <| three_imm p [V256] VPERM2I128
  | 3, 3, 0xf0 => only p.w <| lengths_alone p [V128] <| modrm_gpr p G64 fun n o => imm8 fun i =>
      done (RORX (gpr_at G64 n) o i)
  | _, _, _ => fail

/-- The instruction under EVEX of an opcode map, an implied prefix and an opcode. -/
def evex_instruction (map pp op : Nat) : reader :=
  let here := some (vec_at p.z)
  let whole := some (vec_mem_width p.z)
  let all := [V128, V256, V512]
  let long := [V256, V512]
  match map, pp, op with
  | 1, 1, 0x61 => three p long VPUNPCKLWD
  | 1, 1, 0x62 => only (!p.w) <| three p long VPUNPCKLDQ
  | 1, 1, 0x69 => three p long VPUNPCKHWD
  | 1, 1, 0x6a => only (!p.w) <| three p long VPUNPCKHDQ
  | 1, 1, 0x6c => only p.w <| three p long VPUNPCKLQDQ
  | 1, 1, 0x6d => only p.w <| three p all VPUNPCKHQDQ
  | 1, 1, 0x6f => only p.w <| into p all here none VMOVDQA64
  | 1, 1, 0x70 => only (!p.w) <| shuffle_imm p long VPSHUFD
  | 1, 1, 0x72 =>
    if p.w then shift_imm p all fun | 1 => some VPROLQ | _ => none
    else shift_imm p long fun | 2 => some VPSRLD | 6 => some VPSLLD | _ => none
  | 1, 1, 0x7e => only p.w <| out_of p [V128] (some (gpr_at G64)) (some M64) VMOVQ
  | 1, 1, 0xef => only p.w <| three p all VPXORQ
  | 1, 1, 0xf9 => three p long VPSUBW
  | 1, 1, 0xfd => three p all VPADDW
  | 1, 2, 0x6f => only p.w <| into p all here whole VMOVDQU64
  | 1, 2, 0x7f => only p.w <| out_of p all here whole VMOVDQU64
  | 2, 1, 0x15 => only p.w <| three p long VPROLVQ
  | 2, 1, 0x52 => only (!p.w) <| three p long VPDPWSSD
  | 2, 1, 0x58 => only (!p.w) <| into p long none (some M32) VPBROADCASTD
  | 2, 1, 0x59 => only p.w <| into p all none (some M64) VPBROADCASTQ
  | 2, 1, 0x5a => only (!p.w) <| into p long none (some M128) VBROADCASTI32X4
  | 2, 1, 0x75 => only p.w <| three p long VPERMI2W
  | 2, 1, 0x7c => only p.w <| into p long (some (gpr_at G64)) none VPBROADCASTQ
  | 2, 1, 0xdc => three p all VAESENC
  | 2, 1, 0xdd => three p all VAESENCLAST
  | 2, 2, 0x33 => only (!p.w) <| out_of p [V512] (some (vec_at V256)) none VPMOVDW
  | 3, 1, 0x25 => only p.w <| three_imm p all VPTERNLOGQ
  | 3, 1, 0x39 => only (!p.w) <| extract p long VEXTRACTI32X4
  | 3, 1, 0x43 => only p.w <| three_imm p long VSHUFI64X2
  | _, _, _ => fail

end

/-- The vector length in the last byte of a VEX prefix. -/
def vex_length (n : Nat) : vec_width := if bit n 2 == 1 then V256 else V128

/-- The instruction after the byte `C5`, which starts a VEX prefix of two bytes. -/
def after_vex2 : reader :=
  next fun a => next <| vex_instruction
    { r := 8 - 8 * bit a 7, x := 0, b := 0, w := false, v := 15 - a / 8 % 16, z := vex_length a }
    1 (a % 4)

/-- The instruction after the byte `C4`, which starts a VEX prefix of three bytes. -/
def after_vex3 : reader :=
  next fun a => next fun c => next <| vex_instruction
    { r := 8 - 8 * bit a 7, x := 8 - 8 * bit a 6, b := 8 - 8 * bit a 5, w := bit c 7 == 1,
      v := 15 - c / 8 % 16, z := vex_length c }
    (a % 32) (c % 4)

/-- The instruction after the byte `62`, which starts an EVEX prefix. The fields for a mask, for
zeroing and for broadcast or rounding are zero. -/
def after_evex : reader :=
  next fun a => next fun c => next fun d =>
    only (bit c 2 == 1 && d &&& 0x97 == 0 && d / 32 != 3) <| next <| evex_instruction
      { r := 24 - 8 * bit a 7 - 16 * bit a 4, x := 8 - 8 * bit a 6, b := 8 - 8 * bit a 5,
        w := bit c 7 == 1, v := 31 - c / 8 % 16 - 16 * bit d 3,
        z := match d / 32 with | 0 => V128 | 1 => V256 | _ => V512, evex := true }
      (a % 16) (c % 4)

/-! ## The decoder -/

/-- The reader of one instruction. -/
def one_instruction : reader :=
  next fun
    | 0x62 => after_evex
    | 0xc5 => after_vex2
    | 0xc4 => after_vex3
    | 0xc3 => done RET
    | 0x74 => imm8 fun i => done (JCC .IfZero i)
    | 0x75 => imm8 fun i => done (JCC .IfNotZero i)
    | 0x0f => next fun
      | 0x84 => imm32 fun i => done (JCC .IfZero i)
      | 0x85 => imm32 fun i => done (JCC .IfNotZero i)
      | _ => fail
    | 0xf3 => after_byte 0x0f <| after_byte 0x1e <| after_byte 0xfa <| done ENDBR64
    | n => if n / 16 == 4 then after_rex n else general { r := 0, x := 0, b := 0, w := false } n

/-- The last check of the decoder. It lets pass a jump that does not lead to the next instruction
either way, the return, the landing pad and the instructions of `wide_class`. -/
def admitted : instruction → Bool
  | JCC _ o => o != Imm8 0 && o != Imm32 0
  | RET => true
  | ENDBR64 => true
  | i => wide_class i

/-- The instruction at the start of the bytes, and the bytes after it. -/
def decode (l : List (BitVec 8)) : Option (instruction × List (BitVec 8)) :=
  (one_instruction.run l).filter fun r => admitted r.1

end FrodoAsm.X86
